/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-!
# Restriction of functions to a closed subscheme of an affine morphism

Let `f : Y ⟶ X` be a morphism of schemes and `V(I)` a closed subscheme of `Y`, given by an ideal
sheaf `I`, with inclusion `ι : V(I) ⟶ Y`. Restriction of functions along `ι`, pushed forward to
`X`, is a morphism `f_* 𝒪_Y ⟶ (f ∘ ι)_* 𝒪_{V(I)}`
(`AlgebraicGeometry.Scheme.IdealSheafData.restrictFunctions`), which is an epimorphism when `f` is
affine (`AlgebraicGeometry.Scheme.IdealSheafData.epi_restrictFunctions`).

When `f` is affine, over an affine open `U` of `X` the ideal of `V(I) ×_X U` in the affine scheme
`Y ×_X U` is the image of the kernel of restriction of functions over `U`, under the identification
of the sections of `f_* 𝒪_Y` over `U` with the global functions on `Y ×_X U`
(`AlgebraicGeometry.Scheme.IdealSheafData.restrictScalars_ideal_comap_pullbackFst`).

When `f ∘ ι : V(I) ⟶ X` is finite locally free, the functions on `V(I)`, pushed forward to `X`,
form a finite locally free sheaf `(f ∘ ι)_* 𝒪_{V(I)}`
(`AlgebraicGeometry.Scheme.IdealSheafData.subschemeFunctions`), of rank `k` when `f ∘ ι` has
constant rank `k` (`AlgebraicGeometry.Scheme.IdealSheafData.rank_subschemeFunctions`).

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.restrictFunctions I f`: restriction of functions
  `f_* 𝒪_Y ⟶ (f ∘ ι)_* 𝒪_{V(I)}`.
* `AlgebraicGeometry.Scheme.IdealSheafData.subschemeFunctions I f`: the finite locally free sheaf
  `(f ∘ ι)_* 𝒪_{V(I)}` on `X`, when `f ∘ ι` is finite locally free.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.epi_restrictFunctions`: restriction of functions is an
  epimorphism when `f` is affine.
* `AlgebraicGeometry.Scheme.IdealSheafData.restrictScalars_ideal_comap_pullbackFst`: over an affine
  open `U` of `X`, the ideal of `V(I) ×_X U` is the image of the kernel of restriction of functions.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : Y ⟶ X)

/-- Restriction of functions from `Y` to the closed subscheme `V(I)`, pushed forward to `X`. -/
noncomputable def restrictFunctions :
    f.pushforwardStructureAlgebra.X ⟶ (I.subschemeι ≫ f).pushforwardStructureAlgebra.X :=
  (Scheme.Hom.pushforwardStructureAlgebraMap I.subschemeι rfl).hom.hom

/-- Restriction of functions is restriction of sections along the inclusion of `V(I)`. -/
@[simp]
theorem restrictFunctions_app (U : X.Opens) (x : Γ(f.pushforwardStructureAlgebra.X, U)) :
    (I.restrictFunctions f).app U x = I.subschemeι.app (f ⁻¹ᵁ U) x := by
  have h := Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply I.subschemeι rfl U x
  rw [CommMon.sectionsAlgHom_apply, Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply]
    at h
  refine h.trans ((RingEquiv.symm_apply_eq _).2 ?_)
  refine Eq.trans ?_ (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply _ _ _).symm
  rw [Scheme.Hom.app_eq_appLE]
  -- the two sides differ only in how the open `f ⁻¹ᵁ U` is presented
  rfl

/-- When `f` is affine, restriction of functions `f_* 𝒪_Y ⟶ (f ∘ ι)_* 𝒪_{V(I)}` to a closed
subscheme is an epimorphism: it is surjective on sections over every affine open of `X`. -/
instance epi_restrictFunctions [IsAffineHom f] : Epi (I.restrictFunctions f) := by
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU y ↦ ?_
  obtain ⟨x, hx⟩ := Scheme.Hom.app_surjective I.subschemeι (f ⁻¹ᵁ U) (hU.preimage f) y
  exact ⟨x, (I.restrictFunctions_app f U x).trans hx⟩

/-- Over an affine open `U` of `X`, the ideal of `V(I) ×_X U` in `Y ×_X U` is the image of the
kernel of restriction of functions over `U`, under the identification of the sections of `f_* 𝒪_Y`
over `U` with the global functions on `Y ×_X U`. -/
theorem restrictScalars_ideal_comap_pullbackFst [IsAffineHom f] (U : X.affineOpens) :
    ((I.comap (pullback.fst f U.property.fromSpec)).ideal
        ⟨⊤, isAffineOpen_top _⟩).restrictScalars Γ(X, U.val) =
      (LinearMap.ker ((I.restrictFunctions f).appₗ U.val)).map
        (f.pushforwardSectionsLinearEquiv U.property).toLinearMap := by
  have hle :=
    (Scheme.Hom.isPullback_pullbackFst_fromSpec f U.property).toCommSq.top_le_preimage_preimage
  rw [I.ideal_comap_of_le (pullback.fst f U.property.fromSpec)
    ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩ ⟨⊤, isAffineOpen_top _⟩ hle]
  let σ := f.pushforwardStructureAlgebraSectionsRingEquiv U.val
  let φ := (pullback.fst f U.property.fromSpec).appLE
    (⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩ : Y.affineOpens).val
    (⟨⊤, isAffineOpen_top _⟩ : (Limits.pullback f U.property.fromSpec).affineOpens).val hle
  have he (x : Γ(f.pushforwardStructureAlgebra.X, U.val)) :
      f.pushforwardSectionsLinearEquiv U.property x = φ (σ x) :=
    (Scheme.Hom.pushforwardSectionsLinearEquiv_apply _ _ x).trans
      (congrArg φ (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply _ _ x).symm)
  have hker (x : Γ(f.pushforwardStructureAlgebra.X, U.val)) :
      x ∈ LinearMap.ker ((I.restrictFunctions f).appₗ U.val) ↔
        σ x ∈ I.ideal ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩ := by
    rw [LinearMap.mem_ker, Scheme.Modules.Hom.appₗ_apply, restrictFunctions_app,
      ← I.ker_subschemeι_app ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩, RingHom.mem_ker,
      Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply]
    -- the sections of `f_* 𝒪_Y` over `U` are those of `𝒪_Y` over `f ⁻¹ U`
    rfl
  have := f.isIso_pullbackFst_fromSpec_appLE U.property
  have hφ : Function.Bijective φ := ConcreteCategory.bijective_of_isIso _
  ext y
  obtain ⟨x, rfl⟩ := (f.pushforwardSectionsLinearEquiv U.property).surjective y
  rw [Submodule.restrictScalars_mem]
  nth_rw 1 [he]
  rw [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ hφ, ← hker]
  exact ⟨fun hx ↦ Submodule.mem_map_of_mem hx, fun ⟨x', hx', h⟩ ↦ LinearEquiv.injective _ h ▸ hx'⟩

section FiniteLocallyFree

variable [IsFinite (I.subschemeι ≫ f)] [AlgebraicGeometry.Flat (I.subschemeι ≫ f)]
  [LocallyOfFinitePresentation (I.subschemeι ≫ f)]

/-- The functions on the closed subscheme `V(I)` of `Y`, pushed forward to `X` along `f ∘ ι`: a
finite locally free sheaf on `X` when `f ∘ ι` is finite locally free. -/
noncomputable abbrev subschemeFunctions : FiniteLocallyFreeSheaf X :=
  ⟨(I.subschemeι ≫ f).pushforwardStructureAlgebra.X, by
    rw [Scheme.Hom.pushforwardStructureAlgebra_X]
    exact Scheme.Modules.isFiniteLocallyFree_pushforward_unit _⟩

/-- The functions on `V(I)` have rank `k` at every point when `V(I)` has rank `k` over `X`. -/
theorem rank_subschemeFunctions {k : ℕ} (hk : ∀ x, (I.subschemeι ≫ f).finrank x = k) (x : X) :
    (I.subschemeFunctions f).rank x = k := by
  have : I.subschemeFunctions f = (FiniteLocallyFreeSheaf.pushforward (I.subschemeι ≫ f)).obj
      (𝟙_ (FiniteLocallyFreeSheaf I.subscheme)) :=
    ObjectProperty.FullSubcategory.ext ((Scheme.Hom.pushforwardStructureAlgebra_X _).trans
      (FiniteLocallyFreeSheaf.pushforward_obj_obj _ (𝟙_ (FiniteLocallyFreeSheaf I.subscheme))).symm)
  rw [this]
  exact (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply _ x).trans (hk x)

end FiniteLocallyFree

end AlgebraicGeometry.Scheme.IdealSheafData
