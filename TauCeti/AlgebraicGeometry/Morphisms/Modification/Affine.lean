/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
public import TauCeti.RingTheory.UniversallyJapanese
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.LinearAlgebra.Exact

/-!
# Affineness descends along finite modifications in dimension at most one

Let `f : Y ⟶ X` be a finite, scheme-theoretically dominant modification of a Noetherian scheme
`X` of Krull dimension at most one which is locally of finite type over an Artinian ring `R`,
for instance the normalization of a curve over a field. Then `X` is affine exactly when `Y` is.
This is the dimension-one case of Chevalley's theorem that the target of a finite surjective
morphism from an affine scheme is affine, for a finite modification.

The proof avoids the general dévissage. Write `Q = coker(𝒪_X ⟶ f_* 𝒪_Y)`. Global sections are
left exact, so `Γ(X, 𝒪_X) → Γ(Y, 𝒪_Y) → Γ(X, Q)` is exact, and `Γ(X, Q)` is a finitely generated
`R`-module because `Q` is pushed forward from the Artinian conductor subscheme
(`AlgebraicGeometry.Scheme.Hom.moduleFinite_globalSections_cokernel_unitToPushforwardObjUnit`).
Hence `Γ(Y, 𝒪_Y)` is a finite `Γ(X, 𝒪_X)`-algebra. If `Y` is affine, the composite of `f` with
`X ⟶ Spec Γ(X, 𝒪_X)` is therefore finite. As `f` is surjective, the morphism
`X ⟶ Spec Γ(X, 𝒪_X)` is then universally closed, and its fibres are the images of the finite
fibres of the composite. So it is proper and locally quasi-finite, hence finite by Zariski's main
theorem (`AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`), and `X` is affine.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_appTop_of_isModification`: for such `f`, the global
  functions of `Y` form a finite algebra over the global functions of `X`.
* `AlgebraicGeometry.Scheme.Hom.isAffine_of_isModification`: if moreover `X` is separated over
  `R` and `Y` is affine, then `X` is affine.
* `AlgebraicGeometry.Scheme.Hom.isAffine_iff_of_isModification`: `X` is affine if and only if `Y`
  is.
* `AlgebraicGeometry.Scheme.isAffine_iff_isAffine_normalization`: an integral scheme of dimension
  at most one, separated and of finite type over a field, is affine if and only if its
  normalization is affine.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise III.4.2 (Chevalley's
  theorem).
* [Stacks Project, Lemma 33.43.4](https://stacks.math.columbia.edu/tag/0A26), whose proof reduces
  the affineness of a curve to that of its normalization.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [IsModification f]
  [IsSchemeTheoreticallyDominant f] [IsNoetherian X]
  (R : Type u) [CommRing R] [IsArtinianRing R] [X.Over (Spec (.of R))]

/-- **Global functions along a finite modification in dimension at most one.** If `f : Y ⟶ X` is
a finite, scheme-theoretically dominant modification of a Noetherian scheme `X` of Krull dimension
at most one which is locally of finite type over an Artinian ring `R`, then `Γ(Y, 𝒪_Y)` is a
finite `Γ(X, 𝒪_X)`-algebra along `f`. -/
theorem finite_appTop_of_isModification [LocallyOfFiniteType (X ↘ Spec (.of R))]
    (hX : topologicalKrullDim X ≤ 1) : f.appTop.hom.Finite := by
  let φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : Mono φ := f.mono_unitToPushforwardObjUnit
  -- Global sections are left exact, so `Γ(X, 𝒪_X) → Γ(Y, 𝒪_Y) → Γ(X, Q)` is exact.
  have hexact : Function.Exact (Scheme.Modules.Hom.app φ ⊤)
      (Scheme.Modules.Hom.app (cokernel.π φ) ⊤) :=
    exact_sections (TauCeti.cokernelSequence_shortExact φ)
  let _ : Algebra Γ(X, ⊤) Γ(Y, f ⁻¹ᵁ ⊤) := (f.app ⊤).hom.toAlgebra
  -- The second map is `Γ(X, 𝒪_X)`-linear for the module structure given by `f.app ⊤`.
  let g : Γ(Y, f ⁻¹ᵁ ⊤) →ₗ[Γ(X, ⊤)] Γ((cokernel φ : X.Modules), ⊤) :=
    { toFun y := Scheme.Modules.Hom.app (cokernel.π φ) ⊤ y
      map_add' := map_add _
      map_smul' r y := by
        have h := (Scheme.Modules.pushforwardUnitSectionsLinearEquiv f ⊤).symm.map_smul r y
        rw [Scheme.Modules.pushforwardUnitSectionsLinearEquiv_symm_apply,
          Scheme.Modules.pushforwardUnitSectionsLinearEquiv_symm_apply] at h
        rw [RingHom.id_apply, h]
        exact Scheme.Modules.Hom.app_smul (cokernel.π φ) r y }
  have hexact' : Function.Exact (Algebra.linearMap Γ(X, ⊤) Γ(Y, f ⁻¹ᵁ ⊤)) g := by
    intro y
    refine (hexact y).trans ?_
    simp only [Set.mem_range, Algebra.linearMap_apply, RingHom.algebraMap_toAlgebra]
    -- On sections, `unitToPushforwardObjUnit` is `f.app ⊤` by definition
    -- (`SheafOfModules.unitToPushforwardObjUnit_val_app_apply`).
    exact Iff.rfl
  -- `Γ(X, Q)` is Noetherian over `Γ(X, 𝒪_X)`, since it is so over `R`, which acts through
  -- `Γ(X, 𝒪_X)`.
  let _ : Algebra R Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections R X).toAlgebra
  have : IsScalarTower R Γ(X, ⊤) Γ((cokernel φ : X.Modules), ⊤) :=
    .of_algebraMap_smul fun c x ↦ by
      rw [RingHom.algebraMap_toAlgebra, Scheme.Modules.base_smul_globalSections]
  have : Module.Finite R Γ((cokernel φ : X.Modules), ⊤) :=
    f.moduleFinite_globalSections_cokernel_unitToPushforwardObjUnit R hX
  have : _root_.IsNoetherian Γ(X, ⊤) Γ((cokernel φ : X.Modules), ⊤) :=
    isNoetherian_of_tower R inferInstance
  -- `RingHom.Finite` is finiteness of the module structure given by `f.appTop`.
  exact hexact'.moduleFinite

include f in
/-- **Chevalley's theorem for finite modifications in dimension at most one.** Let `f : Y ⟶ X` be
a finite, scheme-theoretically dominant modification of a Noetherian scheme `X` of Krull
dimension at most one which is separated and locally of finite type over an Artinian ring `R`.
If `Y` is affine, then so is `X`. -/
theorem isAffine_of_isModification [IsSeparated (X ↘ Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (hX : topologicalKrullDim X ≤ 1) [IsAffine Y] :
    IsAffine X := by
  -- The composite `Y ⟶ X ⟶ Spec Γ(X, 𝒪_X)` is `Spec` of `f.appTop` after `Y ≅ Spec Γ(Y, 𝒪_Y)`,
  -- hence finite.
  have : IsFinite (Spec.map f.appTop) :=
    (IsFinite.SpecMap_iff _).mpr (f.finite_appTop_of_isModification R hX)
  have : IsFinite (f ≫ X.toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality]
    infer_instance
  -- Since `f` is surjective, `X ⟶ Spec Γ(X, 𝒪_X)` is universally closed with finite fibres.
  have : UniversallyClosed X.toSpecΓ := .of_comp_surjective f X.toSpecΓ
  -- It is separated and locally of finite type, as its composite with `Spec Γ(X, 𝒪_X) ⟶ Spec R`
  -- is the structure morphism of `X`.
  let β := CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections R X)
  have hβ : X.toSpecΓ ≫ Spec.map β = X ↘ Spec (.of R) :=
    X.toSpecΓ_SpecMap_baseRingToGlobalSections R
  have : LocallyOfFiniteType (X.toSpecΓ ≫ Spec.map β) := hβ ▸ inferInstance
  have : IsSeparated (X.toSpecΓ ≫ Spec.map β) := hβ ▸ inferInstance
  have : LocallyOfFiniteType X.toSpecΓ := locallyOfFiniteType_of_comp _ (Spec.map β)
  have : IsSeparated X.toSpecΓ := .of_comp _ (Spec.map β)
  have : IsProper X.toSpecΓ := ⟨⟩
  have : LocallyQuasiFinite X.toSpecΓ := .of_finite_preimage_singleton _ fun x ↦ by
    rw [← Set.image_preimage_eq (X.toSpecΓ ⁻¹' {x}) f.surjective, ← Set.preimage_comp]
    exact ((f ≫ X.toSpecΓ).finite_preimage_singleton x).image f
  -- By Zariski's main theorem, `X ⟶ Spec Γ(X, 𝒪_X)` is finite, in particular affine.
  have : IsFinite X.toSpecΓ := .of_isProper_of_locallyQuasiFinite _
  exact isAffine_of_isAffineHom X.toSpecΓ

include f in
/-- A finite, scheme-theoretically dominant modification `f : Y ⟶ X` of a Noetherian scheme `X` of
Krull dimension at most one which is separated and locally of finite type over an Artinian ring
has affine target exactly when it has affine source. -/
theorem isAffine_iff_of_isModification [IsSeparated (X ↘ Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (hX : topologicalKrullDim X ≤ 1) :
    IsAffine X ↔ IsAffine Y :=
  ⟨fun _ ↦ isAffine_of_isAffineHom f, fun _ ↦ f.isAffine_of_isModification R hX⟩

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X] (R : Type u) [CommRing R] [IsArtinianRing R]
  [TauCeti.Ring.IsUniversallyJapanese R] [X.Over (Spec (.of R))]

/-- An integral scheme of Krull dimension at most one which is separated and of finite type over an
Artinian universally Japanese ring `R` (for instance a field) is affine exactly when its
normalization is affine. -/
theorem isAffine_iff_isAffine_normalization [IsSeparated (X ↘ Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))]
    (hX : topologicalKrullDim X ≤ 1) :
    IsAffine X ↔ IsAffine (X.fromSpecStalk (genericPoint X)).normalization := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  have : IsSchemeTheoreticallyDominant (X.fromSpecStalk (genericPoint X)) := .of_isDominant _
  have : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (X ↘ Spec (.of R))
  exact (X.fromSpecStalk (genericPoint X)).fromNormalization.isAffine_iff_of_isModification R hX

end AlgebraicGeometry.Scheme
