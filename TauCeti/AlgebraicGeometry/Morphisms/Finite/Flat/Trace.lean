/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.RingTheory.Trace.Projective
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.ProjectionFormula
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# The trace of a finite locally free morphism of schemes

Let `π : X ⟶ Y` be a finite, flat morphism of schemes which is locally of finite presentation.
Over an affine open `V` of `Y` the ring of functions on `π ⁻¹ᵁ V` is a finite projective algebra
over the ring of functions on `V`, so it has a trace `Algebra.projectiveTrace`. These traces
commute with restriction and glue to a morphism of `𝒪_Y`-modules `Tr_π : π_* 𝒪_X ⟶ 𝒪_Y`.

For a quasi-coherent `𝒪_Y`-module `M`, the projection formula `π_* π^* M ≅ M ⊗ π_* 𝒪_X` turns
`M ⊗ Tr_π` into a trace `π_* π^* M ⟶ M` with coefficients in `M`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.trace π`: the trace `π_* 𝒪_X ⟶ 𝒪_Y`.
* `AlgebraicGeometry.Scheme.Hom.pushforwardPullbackTrace π M`: the trace `π_* π^* M ⟶ M`.

## Main statements

* `AlgebraicGeometry.Scheme.Hom.trace_app_apply`: over an affine open `V`, the trace is the trace
  of the finite projective algebra `Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)`.
* `AlgebraicGeometry.Scheme.Hom.pushforwardPullbackTrace_app_smul_pullbackSections`: the trace
  with coefficients sends `b • π^* m` to `Tr_π(b) • m`. Over an affine open,
  `Scheme.Hom.pushforwardPullbackTrace_app_smul_pullbackSections_of_isAffineOpen` writes `Tr_π(b)`
  as the trace of the finite projective algebra.
* `AlgebraicGeometry.Scheme.Hom.pushforward_map_pullback_map_comp_pushforwardPullbackTrace`: the
  trace with coefficients is natural in `M`.

## References

* The Stacks Project, Section 49.3 (0BVH), the trace of a finite locally free morphism, and
  Exercise 111.22.7 (02DV), the trace of a finite locally free algebra.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]

/-- The trace over an affine open of the target, as a linear map on the sections of `π_* 𝒪_X`. -/
private noncomputable def affineTrace {V : Y.Opens} (hV : IsAffineOpen V) :
    Γ((Scheme.Modules.pushforward π).obj (SheafOfModules.unit X.ringCatSheaf), V) →ₗ[Γ(Y, V)]
      Γ(Y, V) :=
  letI := (π.app V).hom.toAlgebra
  haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
  haveI := π.projective_app ⟨V, hV⟩
  Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) ∘ₗ
    (Scheme.Modules.pushforwardUnitSectionsLinearEquiv π V).toLinearMap

private theorem affineTrace_apply {V : Y.Opens} (hV : IsAffineOpen V) (s : Γ(X, π ⁻¹ᵁ V)) :
    letI := (π.app V).hom.toAlgebra
    haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
    haveI := π.projective_app ⟨V, hV⟩
    π.affineTrace hV s = Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) s :=
  letI := (π.app V).hom.toAlgebra
  haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
  haveI := π.projective_app ⟨V, hV⟩
  congrArg (Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V))
    (Scheme.Modules.pushforwardUnitSectionsLinearEquiv_apply π V s)

private theorem affineTrace_restrict {V V' : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (h : V' ≤ V) (s : Γ(X, π ⁻¹ᵁ V)) :
    π.affineTrace hV' (X.presheaf.map (homOfLE (π.preimage_mono h)).op s) =
      Y.presheaf.map (homOfLE h).op (π.affineTrace hV s) := by
  let := (π.app V).hom.toAlgebra
  let := (π.app V').hom.toAlgebra
  let := (Y.presheaf.map (homOfLE h).op).hom.toAlgebra
  let := (X.presheaf.map (homOfLE (π.preimage_mono h)).op).hom.toAlgebra
  let := (Y.presheaf.map (homOfLE h).op ≫ π.app V').hom.toAlgebra
  obtain ⟨_, _, _, ⟨_, _⟩, _, _⟩ := π.isPushout_and_projective_app_restrict hV hV' h
  -- The algebra maps in the pushout lemma are the two restriction maps, by the definition of the
  -- algebra structures above.
  exact (π.affineTrace_apply hV' _).trans <|
    (Algebra.projectiveTrace_algebraMap_of_isPushout Γ(Y, V') Γ(X, π ⁻¹ᵁ V') s).trans
      (congrArg (Y.presheaf.map (homOfLE h).op) (π.affineTrace_apply hV s).symm)

/-- **The trace `π_* 𝒪_X ⟶ 𝒪_Y` of a finite locally free morphism `π : X ⟶ Y`**, the morphism of
`𝒪_Y`-modules which over every affine open `V` of `Y` is the trace of the finite projective algebra
`Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)` (`AlgebraicGeometry.Scheme.Hom.trace_app_apply`). -/
noncomputable def trace :
    (Scheme.Modules.pushforward π).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  TauCeti.SheafOfModules.homOfIsBasis Y.isBasis_range_affineOpens
    (fun V ↦ π.affineTrace V.property)
    (fun {V V'} i s ↦ π.affineTrace_restrict V'.property V.property i.le s)

/-- Over an affine open `V` of `Y`, the trace of a finite locally free morphism is the trace of the
finite projective algebra `Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)`. -/
theorem trace_app_apply {V : Y.Opens} (hV : IsAffineOpen V) (s : Γ(X, π ⁻¹ᵁ V)) :
    letI := (π.app V).hom.toAlgebra
    haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
    haveI := π.projective_app ⟨V, hV⟩
    Scheme.Modules.Hom.app π.trace V s = Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) s :=
  (TauCeti.SheafOfModules.homOfIsBasis_app Y.isBasis_range_affineOpens
    (M := (Scheme.Modules.pushforward π).obj (SheafOfModules.unit X.ringCatSheaf))
    (N := SheafOfModules.unit Y.ringCatSheaf) (fun V ↦ π.affineTrace V.property)
    (fun {V V'} i s ↦ π.affineTrace_restrict V'.property V.property i.le s) ⟨V, hV⟩ s).trans
    (π.affineTrace_apply hV s)

/-! ### The trace with coefficients -/

open MonoidalCategory Scheme.Modules

/-- **The trace `π_* π^* M ⟶ M` of a finite locally free morphism `π`, with coefficients in a
quasi-coherent module `M`.** It is the projection formula
`π_* π^* M ≅ π_* (π^* M ⊗ 𝒪_X) ≅ M ⊗ π_* 𝒪_X` followed by `M ⊗ Tr_π : M ⊗ π_* 𝒪_X ⟶ M ⊗ 𝒪_Y ≅ M`.
It sends `b • π^* m` to `Tr_π(b) • m`
(`AlgebraicGeometry.Scheme.Hom.pushforwardPullbackTrace_app_smul_pullbackSections`). -/
noncomputable def pushforwardPullbackTrace (M : Y.Modules) [M.IsQuasicoherent] :
    (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj M) ⟶ M :=
  (Scheme.Modules.pushforward π).map (ρ_ _).inv ≫
    CategoryTheory.inv (π.tensorPushforwardHom M (𝟙_ X.Modules)) ≫
      whiskerLeft M (Y₁ := (Scheme.Modules.pushforward π).obj (𝟙_ X.Modules)) (Y₂ := 𝟙_ Y.Modules)
        π.trace ≫ (ρ_ M).hom

/-- The trace with coefficients is the inverse of the projection formula followed by the trace of
`π` on the second factor. -/
theorem pushforwardPullbackTrace_def (M : Y.Modules) [M.IsQuasicoherent] :
    π.pushforwardPullbackTrace M =
      (Scheme.Modules.pushforward π).map (ρ_ _).inv ≫
        CategoryTheory.inv (π.tensorPushforwardHom M (𝟙_ X.Modules)) ≫
          whiskerLeft M (Y₁ := (Scheme.Modules.pushforward π).obj (𝟙_ X.Modules))
            (Y₂ := 𝟙_ Y.Modules) π.trace ≫ (ρ_ M).hom :=
  (rfl)

/-- The trace with coefficients sends `b • π^* m`, for a function `b` on `π ⁻¹ᵁ V` and a section
`m` of `M` over an open `V` of `Y`, to `Tr_π(b) • m`. The value `Tr_π(b)` is a section of the unit
module `𝒪_Y` over `V`, read as a function on `V` so that it acts on `m`. -/
theorem pushforwardPullbackTrace_app_smul_pullbackSections (M : Y.Modules) [M.IsQuasicoherent]
    {V : Y.Opens} (b : Γ(X, π ⁻¹ᵁ V)) (m : Γ(M, V)) :
    (π.pushforwardPullbackTrace M).app V (b • π.pullbackSections M V m) =
      (by exact π.trace.app V b : Γ(Y, V)) • m := by
  -- The section `b • π^* m` is the image of `m ⊗ b` under the projection formula.
  have h : ((Scheme.Modules.pushforward π).map (ρ_ _).inv).app V (b • π.pullbackSections M V m) =
      (π.tensorPushforwardHom M (𝟙_ X.Modules)).app V
        (tmulRight M (L := (Scheme.Modules.pushforward π).obj (𝟙_ X.Modules)) b m) := by
    refine Eq.trans ?_ (π.tensorPushforwardHom_app_tmulRight M (𝟙_ X.Modules) b m).symm
    rw [Scheme.Modules.pushforward_map_app]
    exact (congrArg ((ρ_ ((Scheme.Modules.pullback π).obj M)).inv.app (π ⁻¹ᵁ V))
      (rightUnitor_hom_app_tmulRight _ b (π.pullbackSections M V m)).symm).trans
      ((ρ_ _).modules_hom_inv_id_app_apply _ _)
  have h' := (asIso (π.tensorPushforwardHom M (𝟙_ X.Modules))).modules_hom_inv_id_app_apply V
    (tmulRight M (L := (Scheme.Modules.pushforward π).obj (𝟙_ X.Modules)) b m)
  rw [asIso_hom, asIso_inv, ← h] at h'
  refine Eq.trans ?_ (rightUnitor_hom_app_tmulRight M (π.trace.app V b) m)
  calc (π.pushforwardPullbackTrace M).app V (b • π.pullbackSections M V m)
      = (ρ_ M).hom.app V ((whiskerLeft M (Y₁ := (Scheme.Modules.pushforward π).obj (𝟙_ X.Modules))
          (Y₂ := 𝟙_ Y.Modules) π.trace).app V
            (tmulRight M (L := (Scheme.Modules.pushforward π).obj (𝟙_ X.Modules)) b m)) := by
        -- After cancelling the projection formula, both sides evaluate the composite
        -- `pushforwardPullbackTrace` factor by factor. The section `b • π^* m` is typed over
        -- `π ⁻¹ᵁ V`, not as a section of `π_* π^* M` over `V`, so the evaluation lemma is
        -- applied by unification rather than by `rw`.
        rw [← h', pushforwardPullbackTrace_def]
        exact (Scheme.Modules.Hom.comp_app_apply _ _ _).trans <|
          (Scheme.Modules.Hom.comp_app_apply _ _ _).trans (Scheme.Modules.Hom.comp_app_apply _ _ _)
    _ = (ρ_ M).hom.app V (tmulRight M (L := 𝟙_ Y.Modules) (π.trace.app V b) m) :=
        congrArg _ (whiskerLeft_app_tmulRight M π.trace b m)

/-- The trace with coefficients sends the pullback `π^* m` of a section `m` of `M` over an open `V`
of `Y` to `Tr_π(1) • m`. -/
theorem pushforwardPullbackTrace_app_pullbackSections (M : Y.Modules) [M.IsQuasicoherent]
    {V : Y.Opens} (m : Γ(M, V)) :
    (π.pushforwardPullbackTrace M).app V (π.pullbackSections M V m) =
      (by exact π.trace.app V (1 : Γ(X, π ⁻¹ᵁ V)) : Γ(Y, V)) • m := by
  rw [← π.pushforwardPullbackTrace_app_smul_pullbackSections M, one_smul]

/-- Over an affine open `V` of `Y`, the trace with coefficients sends `b • π^* m`, for a function
`b` on `π ⁻¹ᵁ V` and a section `m` of `M` over `V`, to `Tr(b) • m`, where `Tr` is the trace of the
finite projective algebra `Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)`. -/
theorem pushforwardPullbackTrace_app_smul_pullbackSections_of_isAffineOpen (M : Y.Modules)
    [M.IsQuasicoherent] {V : Y.Opens} (hV : IsAffineOpen V) (b : Γ(X, π ⁻¹ᵁ V)) (m : Γ(M, V)) :
    letI := (π.app V).hom.toAlgebra
    haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
    haveI := π.projective_app ⟨V, hV⟩
    (π.pushforwardPullbackTrace M).app V (b • π.pullbackSections M V m) =
      Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) b • m :=
  (π.pushforwardPullbackTrace_app_smul_pullbackSections M b m).trans
    (congrArg (· • m) (π.trace_app_apply hV b))

/-- Over an affine open `V` of `Y`, the trace with coefficients sends the pullback `π^* m` of a
section `m` of `M` over `V` to `Tr(1) • m`, where `Tr` is the trace of the finite projective
algebra `Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)`. -/
theorem pushforwardPullbackTrace_app_pullbackSections_of_isAffineOpen (M : Y.Modules)
    [M.IsQuasicoherent] {V : Y.Opens} (hV : IsAffineOpen V) (m : Γ(M, V)) :
    letI := (π.app V).hom.toAlgebra
    haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
    haveI := π.projective_app ⟨V, hV⟩
    (π.pushforwardPullbackTrace M).app V (π.pullbackSections M V m) =
      Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) 1 • m :=
  (π.pushforwardPullbackTrace_app_pullbackSections M m).trans
    (congrArg (· • m) (π.trace_app_apply hV 1))

/-- The trace with coefficients is natural in the quasi-coherent coefficient module. -/
@[reassoc]
theorem pushforward_map_pullback_map_comp_pushforwardPullbackTrace {M N : Y.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) :
    (Scheme.Modules.pushforward π).map ((Scheme.Modules.pullback π).map φ) ≫
        π.pushforwardPullbackTrace N =
      π.pushforwardPullbackTrace M ≫ φ := by
  have h : (Scheme.Modules.pushforward π).map ((Scheme.Modules.pullback π).map φ ▷ 𝟙_ X.Modules) ≫
      CategoryTheory.inv (π.tensorPushforwardHom N (𝟙_ X.Modules)) =
      CategoryTheory.inv (π.tensorPushforwardHom M (𝟙_ X.Modules)) ≫
        φ ▷ (Scheme.Modules.pushforward π).obj (𝟙_ X.Modules) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← tensorPushforwardHom_naturality_left,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  simp only [pushforwardPullbackTrace_def, Category.assoc]
  rw [← Functor.map_comp_assoc, rightUnitor_inv_naturality, Functor.map_comp_assoc, reassoc_of% h,
    ← whisker_exchange_assoc, rightUnitor_naturality]

end AlgebraicGeometry.Scheme.Hom
