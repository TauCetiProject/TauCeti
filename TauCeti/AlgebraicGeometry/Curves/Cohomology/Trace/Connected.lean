/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Trace
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.BaseTower
public import TauCeti.AlgebraicGeometry.Scheme.GlobalFunctions
public import Mathlib.RingTheory.Trace.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular
import Mathlib.RingTheory.Unramified.Field

/-!
# The residue trace over the ground field

For a connected smooth proper curve, the global functions form its field of constants.
The ground-field trace composes `relativeDifferentialsResidueTrace` over the constant field
with the field trace. The normalization is given by
`relativeDifferentialsResidueTrace_eq_finsum_residue`.

## References

* J. Tate, *Residues of differentials on curves*, §§3–4.
* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2), for the duality trace.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [proper : IsProper (X ↘ Spec (.of k))]
  [smooth : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [connected : ConnectedSpace X]

include proper smooth connected in
/-- The global functions of a connected smooth proper curve form a field. -/
theorem isField_curveConstants : IsField Γ(X, ⊤) := by
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  exact X.isField_globalSections_of_isReduced_of_connectedSpace k

/-- The field of constants of a connected smooth proper curve. -/
abbrev curveConstantsField : Field Γ(X, ⊤) :=
  (isField_curveConstants k X).toField

/-- The ground-field algebra on the global functions of a curve. -/
abbrev curveConstantsAlgebra : Algebra k Γ(X, ⊤) :=
  (baseRingToGlobalSections k X).toAlgebra

/-- The structure morphism to the spectrum of the global functions. -/
abbrev curveConstantsOver : X.Over (Spec (.of Γ(X, ⊤))) :=
  ⟨X.toSpecΓ⟩

include proper smooth connected in
/-- The constant field of a connected smooth proper curve is finite over the ground field. -/
theorem finite_curveConstants :
    letI := curveConstantsAlgebra k X
    Module.Finite k Γ(X, ⊤) := by
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  exact finite_baseRingToGlobalSections X k

/-- The constant field of a connected smooth proper curve is separable over the ground field. -/
theorem isSeparable_curveConstants :
    letI := curveConstantsField k X
    letI := curveConstantsAlgebra k X
    Algebra.IsSeparable k Γ(X, ⊤) := by
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  obtain ⟨x, _, hsep⟩ := X.exists_finiteDimensional_residueField_and_isSeparable (k := k)
  exact X.isSeparable_globalSections_of_isSeparable_residueField x (isField_curveConstants k X)

/-- A connected smooth proper curve over the ground field is a curve over its constants. -/
theorem isCurveOver_curveConstants :
    letI := curveConstantsField k X
    letI := curveConstantsOver X
    X.IsCurveOver Γ(X, ⊤) := by
  let _ := curveConstantsField k X
  let _ := curveConstantsOver X
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  let g := Spec.map (CommRingCat.ofHom (baseRingToGlobalSections k X))
  have h : (X ↘ Spec (.of Γ(X, ⊤))) ≫ g = (X ↘ Spec (.of k)) :=
    X.toSpecΓ_SpecMap_baseRingToGlobalSections k
  have : IsProper ((X ↘ Spec (.of Γ(X, ⊤))) ≫ g) := h.symm ▸ inferInstance
  have : IsProper (X ↘ Spec (.of Γ(X, ⊤))) := IsProper.of_comp _ g
  exact { topologicalKrullDim_eq_one := Scheme.IsCurveOver.topologicalKrullDim_eq_one k }

include proper smooth in
omit connected in
/-- The constants are integrally closed in the function field of a smooth proper curve. -/
theorem isIntegrallyClosedIn_curveConstants [IsIntegral X] :
    letI := curveConstantsOver X
    @IsIntegrallyClosedIn Γ(X, ⊤) X.functionField _ _
      (Scheme.functionFieldBaseAlgebra Γ(X, ⊤) X) := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have := Scheme.IsCurveOver.of_smooth k X
  exact X.isIntegrallyClosedIn_toSpecΓ fun x ↦ by
    exact Scheme.isIntegrallyClosed_stalk_of_coheight_le_one (U := ⊤)
      (fun y _ ↦ isDiscreteValuationRing_stalk_of_smooth k y)
      (fun y _ ↦ Scheme.IsCurveOver.coheight_le_one (k := k) y) x trivial

/-- The constant field of a connected smooth proper curve is formally unramified over the
ground field. -/
theorem formallyUnramified_curveConstants :
    letI := curveConstantsAlgebra k X
    Algebra.FormallyUnramified k Γ(X, ⊤) := by
  let _ := curveConstantsField k X
  let _ := curveConstantsAlgebra k X
  have := isSeparable_curveConstants k X
  exact Algebra.FormallyUnramified.of_isSeparable k Γ(X, ⊤)

/-- Relative differentials over the ground field agree with those over the constant field. -/
def relativeDifferentialsCurveConstantsIso :
    letI := curveConstantsOver X
    X.relativeDifferentials k ≅ X.relativeDifferentials Γ(X, ⊤) :=
  letI := curveConstantsAlgebra k X
  letI := curveConstantsOver X
  let _ : Algebra.FormallyUnramified k Γ(X, ⊤) := formallyUnramified_curveConstants k X
  relativeDifferentialsBaseTowerIso
    (X.toSpecΓ_SpecMap_baseRingToGlobalSections k)

/-- The forward comparison over the constants is the base-tower map on differentials. -/
theorem relativeDifferentialsCurveConstantsIso_hom :
    letI := curveConstantsAlgebra k X
    letI := curveConstantsOver X
    (relativeDifferentialsCurveConstantsIso k X).hom =
      relativeDifferentialsBaseTowerHom (X.toSpecΓ_SpecMap_baseRingToGlobalSections k) := by
  let _ := curveConstantsAlgebra k X
  let _ := curveConstantsOver X
  have := formallyUnramified_curveConstants k X
  exact relativeDifferentialsBaseTowerIso_hom (X.toSpecΓ_SpecMap_baseRingToGlobalSections k)

/-- The inverse comparison over the constants is the inverse of the base-tower isomorphism. -/
theorem relativeDifferentialsCurveConstantsIso_inv :
    letI := curveConstantsAlgebra k X
    letI := curveConstantsOver X
    haveI := formallyUnramified_curveConstants k X
    (relativeDifferentialsCurveConstantsIso k X).inv =
      (relativeDifferentialsBaseTowerIso
        (X.toSpecΓ_SpecMap_baseRingToGlobalSections k)).inv := by
  rfl

/-- The forward comparison sends each local differential to the same generator over
the constant field. -/
@[simp↓]
theorem relativeDifferentialsCurveConstantsIso_hom_app_d
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    letI := curveConstantsOver X
    (relativeDifferentialsCurveConstantsIso k X).hom.val.app U ((X.universalDerivation k).d a) =
      (X.universalDerivation Γ(X, ⊤)).d a := by
  let _ := curveConstantsAlgebra k X
  let _ := curveConstantsOver X
  rw [relativeDifferentialsCurveConstantsIso_hom k X]
  exact relativeDifferentialsBaseTowerHom_app_d
    (X.toSpecΓ_SpecMap_baseRingToGlobalSections k) U a

/-- The inverse comparison sends each local differential to the same generator over
the ground field. -/
@[simp↓]
theorem relativeDifferentialsCurveConstantsIso_inv_app_d
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    letI := curveConstantsOver X
    (relativeDifferentialsCurveConstantsIso k X).inv.val.app U
        ((X.universalDerivation Γ(X, ⊤)).d a) = (X.universalDerivation k).d a := by
  let _ := curveConstantsAlgebra k X
  let _ := curveConstantsOver X
  have := formallyUnramified_curveConstants k X
  rw [relativeDifferentialsCurveConstantsIso_inv k X]
  exact relativeDifferentialsBaseTowerIso_inv_app_d
    (X.toSpecΓ_SpecMap_baseRingToGlobalSections k) U a

/-- The differential comparison induces a ground-field linear equivalence on cohomology. -/
def cohomologyRelativeDifferentialsCurveConstantsLinearEquiv (n : ℕ) :
    letI := curveConstantsOver X
    Cohomology (X.relativeDifferentials k) n ≃ₗ[k] Cohomology (X.relativeDifferentials Γ(X, ⊤)) n :=
  cohomologyBaseLinearEquivOfIso k (relativeDifferentialsCurveConstantsIso k X) n

/-- The cohomology comparison is induced by the differential comparison isomorphism. -/
theorem cohomologyRelativeDifferentialsCurveConstantsLinearEquiv_def (n : ℕ) :
    letI := curveConstantsOver X
    cohomologyRelativeDifferentialsCurveConstantsLinearEquiv k X n =
      cohomologyBaseLinearEquivOfIso k (relativeDifferentialsCurveConstantsIso k X) n :=
  (rfl)

include proper smooth connected in
/-- Relative differentials over the constants of a connected smooth proper curve are
invertible. -/
theorem isInvertible_relativeDifferentials_curveConstants :
    letI := curveConstantsOver X
    SheafOfModules.isInvertible X (X.relativeDifferentials Γ(X, ⊤)) := by
  let _ := curveConstantsOver X
  have : SheafOfModules.isInvertible X (X.relativeDifferentials k) :=
    isInvertible_relativeDifferentials k
  exact TauCeti.SheafOfModules.IsInvertible.of_iso (R := X.ringCatSheaf)
    (relativeDifferentialsCurveConstantsIso k X)

/-- The canonical residue trace over the constant field together with its nonvanishing. -/
private def nonzeroCurveConstantsResidueTrace :
    letI := curveConstantsField k X
    letI := curveConstantsOver X
    letI := cohomologyBaseModule Γ(X, ⊤) X (X.relativeDifferentials Γ(X, ⊤)) 1
    {τ : Module.Dual Γ(X, ⊤) (Cohomology (X.relativeDifferentials Γ(X, ⊤)) 1) // τ ≠ 0} :=
  letI := curveConstantsField k X
  letI := curveConstantsOver X
  haveI := isCurveOver_curveConstants k X
  haveI : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  haveI := Scheme.IsCurveOver.isNoetherian Γ(X, ⊤) X
  haveI := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of Γ(X, ⊤)))
  haveI := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  haveI := isInvertible_relativeDifferentials_curveConstants k X
  have hF := Scheme.IsCurveOver.isFunctionField (k := Γ(X, ⊤)) (X := X)
  have hk := isIntegrallyClosedIn_curveConstants k X
  have hex := Scheme.IsCurveOver.valuativeCriterion_existence Γ(X, ⊤) X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := Γ(X, ⊤)) (X := X)
  ⟨relativeDifferentialsResidueTrace hF hk hex hdim,
    relativeDifferentialsResidueTrace_ne_zero hF hk hex hdim⟩

/-- The canonical residue trace for a connected smooth proper curve over its constant field. -/
def relativeDifferentialsCurveConstantsResidueTrace :
    letI := curveConstantsField k X
    letI := curveConstantsOver X
    letI := cohomologyBaseModule Γ(X, ⊤) X (X.relativeDifferentials Γ(X, ⊤)) 1
    Module.Dual Γ(X, ⊤) (Cohomology (X.relativeDifferentials Γ(X, ⊤)) 1) :=
  (nonzeroCurveConstantsResidueTrace k X).val

/-- The constant-field trace is the canonical residue trace for the structure map
to the spectrum of the constants. -/
theorem relativeDifferentialsCurveConstantsResidueTrace_eq :
    letI := curveConstantsField k X
    letI := curveConstantsOver X
    letI := cohomologyBaseModule Γ(X, ⊤) X (X.relativeDifferentials Γ(X, ⊤)) 1
    ∀ [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
      [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
      [SheafOfModules.isInvertible X (X.relativeDifferentials Γ(X, ⊤))]
      (hF : @IsFunctionField Γ(X, ⊤) X.functionField _ _
        (Scheme.functionFieldBaseAlgebra Γ(X, ⊤) X))
      (hk : @IsIntegrallyClosedIn Γ(X, ⊤) X.functionField _ _
        (Scheme.functionFieldBaseAlgebra Γ(X, ⊤) X))
      (hex : ValuativeCriterion.Existence (X ↘ Spec (.of Γ(X, ⊤))))
      (hdim : ∀ y : X, Order.coheight y ≤ 1),
      relativeDifferentialsCurveConstantsResidueTrace k X =
        relativeDifferentialsResidueTrace hF hk hex hdim := by
  intros
  -- The construction uses this trace with the instances and proofs supplied by the curve.
  rfl

/-- The residue trace over the constants is nonzero. -/
theorem relativeDifferentialsCurveConstantsResidueTrace_ne_zero :
    letI := curveConstantsField k X
    letI := curveConstantsOver X
    relativeDifferentialsCurveConstantsResidueTrace k X ≠ 0 :=
  (nonzeroCurveConstantsResidueTrace k X).property

/-- The residue trace over the constants surjects onto the constant field. -/
theorem relativeDifferentialsCurveConstantsResidueTrace_surjective :
    letI := curveConstantsField k X
    letI := curveConstantsOver X
    Function.Surjective (relativeDifferentialsCurveConstantsResidueTrace k X) := by
  let _ := curveConstantsField k X
  let _ := curveConstantsOver X
  let _ := cohomologyBaseModule Γ(X, ⊤) X (X.relativeDifferentials Γ(X, ⊤)) 1
  exact surjective_of_ne_zero_of_finrank_eq_one (K := Γ(X, ⊤)) (Module.finrank_self Γ(X, ⊤))
    (relativeDifferentialsCurveConstantsResidueTrace_ne_zero k X)

variable {k X}

/-- The ground-field residue trace of a connected smooth proper curve. -/
def relativeDifferentialsResidueTraceOverGroundFieldOfConnected :
    Module.Dual k (Cohomology (X.relativeDifferentials k) 1) :=
  letI := curveConstantsField k X
  letI := curveConstantsAlgebra k X
  letI := curveConstantsOver X
  letI := cohomologyBaseModule Γ(X, ⊤) X (X.relativeDifferentials Γ(X, ⊤)) 1
  haveI := finite_curveConstants k X
  haveI := isScalarTower_cohomology_of_comp_eq
    (X.toSpecΓ_SpecMap_baseRingToGlobalSections k) (X.relativeDifferentials Γ(X, ⊤)) 1
  let τ := (relativeDifferentialsCurveConstantsResidueTrace k X).restrictScalars k
  (Algebra.trace k Γ(X, ⊤)).comp
    (τ.comp (cohomologyRelativeDifferentialsCurveConstantsLinearEquiv k X 1).toLinearMap)

/-- The ground-field trace compares differential cohomology over the constants, takes its residue
trace, and then takes the field trace. -/
theorem relativeDifferentialsResidueTraceOverGroundFieldOfConnected_apply
    (x : Cohomology (X.relativeDifferentials k) 1) :
    letI := curveConstantsField k X
    letI := curveConstantsAlgebra k X
    haveI := finite_curveConstants k X
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected x =
      Algebra.trace k Γ(X, ⊤) (relativeDifferentialsCurveConstantsResidueTrace k X
        (cohomologyRelativeDifferentialsCurveConstantsLinearEquiv k X 1 x)) :=
  (rfl)

/-- The residue trace of a connected smooth proper curve surjects onto its ground field. -/
theorem relativeDifferentialsResidueTraceOverGroundFieldOfConnected_surjective :
    Function.Surjective
      (relativeDifferentialsResidueTraceOverGroundFieldOfConnected (k := k) (X := X)) := by
  let _ := curveConstantsField k X
  let _ := curveConstantsAlgebra k X
  let _ := curveConstantsOver X
  let _ := cohomologyBaseModule Γ(X, ⊤) X (X.relativeDifferentials Γ(X, ⊤)) 1
  have := finite_curveConstants k X
  have := isSeparable_curveConstants k X
  intro c
  obtain ⟨v, rfl⟩ := Algebra.trace_surjective k Γ(X, ⊤) c
  obtain ⟨x, rfl⟩ := relativeDifferentialsCurveConstantsResidueTrace_surjective k X v
  exact ⟨(cohomologyRelativeDifferentialsCurveConstantsLinearEquiv k X 1).symm x, by
    rw [relativeDifferentialsResidueTraceOverGroundFieldOfConnected_apply,
      LinearEquiv.apply_symm_apply]⟩

end

end TauCeti.AlgebraicGeometry
