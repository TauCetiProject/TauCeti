/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.Connected
public import TauCeti.AlgebraicGeometry.Modules.Differentials.SerreDuality.Quasicoherent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Residue duality over the ground field of a connected curve

For a connected smooth proper curve, `residueTraceDualityEquiv` gives Serre duality over the
field of constants. `LinearMap.dualTransferEquiv` uses the perfect trace pairing to identify
its constant-field-linear functionals with the ground-field-linear functionals.
For every quasi-coherent sheaf, the resulting ground-field residue pairing identifies
morphisms to the relative differentials with the ground-field dual of first cohomology.

## References

* J. Tate, *Residues of differentials on curves*, §§3–4.
* The Stacks Project, [Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

private theorem cohomologyMapBaseLinear_curveConstants_apply {k : Type u} [CommRing k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {F G : X.Modules}
    (φ : F ⟶ G) (n : ℕ) (x : Cohomology F n) :
    letI := curveConstantsOver X
    cohomologyMapBaseLinear k X φ n x = cohomologyMapBaseLinear Γ(X, ⊤) X φ n x := by
  simp only [coe_cohomologyMapBaseLinear]

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [ConnectedSpace X]

/-- For every quasi-coherent sheaf on a connected smooth proper curve, the ground-field
residue trace identifies morphisms to relative differentials with dual first cohomology. -/
theorem bijective_cohomologyFunctionalHom_residueTraceOverGroundFieldOfConnected
    (F : X.Modules) [F.IsQuasicoherent] :
    Function.Bijective
      (cohomologyFunctionalHom (relativeDifferentialsResidueTraceOverGroundFieldOfConnected
        (k := k) (X := X)) F) := by
  let _ := curveConstantsField k X
  let _ := curveConstantsAlgebra k X
  let _ := curveConstantsOver X
  let _ := cohomologyBaseModule Γ(X, ⊤) X F 1
  have := finite_curveConstants k X
  have := isSeparable_curveConstants k X
  have := isCurveOver_curveConstants k X
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian Γ(X, ⊤) X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of Γ(X, ⊤)))
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  have := isInvertible_relativeDifferentials_curveConstants k X
  have := isScalarTower_cohomology_of_comp_eq (X.toSpecΓ_SpecMap_baseRingToGlobalSections k) F 1
  let e := relativeDifferentialsCurveConstantsIso k X
  let hk := isIntegrallyClosedIn_curveConstants k X
  let τ := Algebra.trace k Γ(X, ⊤)
  let T := τ.dualTransferEquiv (M := Cohomology F 1)
  have h (φ : F ⟶ X.relativeDifferentials k) :
      cohomologyFunctionalHom relativeDifferentialsResidueTraceOverGroundFieldOfConnected F φ =
        T (residueTraceDualityEquiv hk F (φ ≫ e.hom)) := by
    ext x
    have htrace :
        relativeDifferentialsResidueTraceOverGroundFieldOfConnected
            (cohomologyMapBaseLinear k X φ 1 x) =
          τ (relativeDifferentialsCurveConstantsResidueTrace k X
            (cohomologyMapBaseLinear Γ(X, ⊤) X (φ ≫ e.hom) 1 x)) := by
      rw [relativeDifferentialsResidueTraceOverGroundFieldOfConnected_apply,
        cohomologyRelativeDifferentialsCurveConstantsLinearEquiv_def,
        cohomologyBaseLinearEquivOfIso_apply, ← LinearMap.comp_apply,
        ← cohomologyMapBaseLinear_comp, cohomologyMapBaseLinear_curveConstants_apply (k := k)]
    calc
      _ = relativeDifferentialsResidueTraceOverGroundFieldOfConnected
          (cohomologyMapBaseLinear k X φ 1 x) := by
        rw [cohomologyFunctionalHom_apply, LinearMap.comp_apply]
      _ = _ := htrace
      _ = _ := by
        simp only [T, LinearMap.dualTransferEquiv_apply, residueTraceDualityEquiv_apply, τ]
        rw [relativeDifferentialsCurveConstantsResidueTrace_eq k X
            (Scheme.IsCurveOver.isFunctionField (k := Γ(X, ⊤)) (X := X)) hk
            (Scheme.IsCurveOver.valuativeCriterion_existence Γ(X, ⊤) X)
            (Scheme.IsCurveOver.coheight_le_one (k := Γ(X, ⊤)))]
        simp only [cohomologyFunctionalHom_apply, LinearMap.comp_apply]
  rw [funext h]
  exact (T.bijective.comp (residueTraceDualityEquiv hk F).bijective).comp e.homToEquiv.bijective

end TauCeti.AlgebraicGeometry
