/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Quotient
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# The classifying section of a finite locally free closed subscheme of an affine morphism

Let `f : Y ⟶ X` be an affine morphism of schemes and `V(I)` a closed subscheme of `Y`, given by an
ideal sheaf `I`, such that `f ∘ ι : V(I) ⟶ X` is finite locally free, where `ι : V(I) ⟶ Y` is the
inclusion. Restriction of functions along `ι`, pushed forward to `X`, is a surjection
`f_* 𝒪_Y ⟶ (f ∘ ι)_* 𝒪_{V(I)}` onto a finite locally free sheaf
(`AlgebraicGeometry.Scheme.IdealSheafData.restrictFunctions`); when `f ∘ ι` has constant rank `k`,
its classifying section `X ⟶ G(k, f_* 𝒪_Y)`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSection`) recovers `V(I)`: the inverse image of
the universal quotient closed subscheme of `G(k, f_* 𝒪_Y) ×_X Y` along `Y ⟶ G(k, f_* 𝒪_Y) ×_X Y`
is `I`
(`AlgebraicGeometry.Scheme.IdealSheafData.comap_grassmannianUniversalIdeal_grassmannianSection`).

Over an affine open `U` of `X`, the ideal of `V(I) ×_X U` in the affine scheme `Y ×_X U` is the
image of the kernel of restriction of functions over `U`, under the identification of the sections
of `f_* 𝒪_Y` over `U` with the global functions on `Y ×_X U`
(`AlgebraicGeometry.Scheme.IdealSheafData.restrictScalars_ideal_comap_pullbackFst`). Comparing the
two ideal sheaves on these affine charts proves the recovery theorem.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.subschemeFunctions I f`: the finite locally free sheaf
  `(f ∘ ι)_* 𝒪_{V(I)}` on `X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.restrictFunctions I f`: restriction of functions
  `f_* 𝒪_Y ⟶ (f ∘ ι)_* 𝒪_{V(I)}`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.restrictScalars_ideal_comap_pullbackFst`: over an affine
  open `U` of `X`, the ideal of `V(I) ×_X U` is the image of the kernel of restriction of functions.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_grassmannianUniversalIdeal_grassmannianSection`:
  the classifying section of restriction of functions recovers `V(I)`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its universal quotient.
-/

public section

universe u

open CategoryTheory Limits TensorProduct Module.Grassmannian MonoidalCategory
  TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : Y ⟶ X) [IsFinite (I.subschemeι ≫ f)]
  [AlgebraicGeometry.Flat (I.subschemeι ≫ f)] [LocallyOfFinitePresentation (I.subschemeι ≫ f)]

/-- The functions on the closed subscheme `V(I)` of `Y`, pushed forward to `X` along `f ∘ ι`: a
finite locally free sheaf on `X` when `f ∘ ι` is finite locally free. -/
noncomputable abbrev subschemeFunctions : FiniteLocallyFreeSheaf X :=
  ⟨(I.subschemeι ≫ f).pushforwardStructureAlgebra.X, by
    rw [Scheme.Hom.pushforwardStructureAlgebra_X]
    exact Scheme.Modules.isFiniteLocallyFree_pushforward_unit _⟩

/-- Restriction of functions from `Y` to the closed subscheme `V(I)`, pushed forward to `X`. -/
noncomputable def restrictFunctions :
    f.pushforwardStructureAlgebra.X ⟶ (I.subschemeFunctions f).obj :=
  (Scheme.Hom.pushforwardStructureAlgebraMap I.subschemeι rfl).hom.hom

/-- Restriction of functions is restriction of sections along the inclusion of `V(I)`. -/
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

/-- Restriction of functions to a closed subscheme is surjective. -/
instance epi_restrictFunctions [IsAffineHom f] : Epi (I.restrictFunctions f) := by
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU y ↦ ?_
  obtain ⟨x, hx⟩ := Scheme.Hom.app_surjective I.subschemeι (f ⁻¹ᵁ U) (hU.preimage f) y
  exact ⟨x, (I.restrictFunctions_app f U x).trans hx⟩

/-- The functions on `V(I)` have rank `k` at every point when `V(I)` has rank `k` over `X`. -/
theorem rank_subschemeFunctions {k : ℕ} (hk : ∀ x, (I.subschemeι ≫ f).finrank x = k) (x : X) :
    (I.subschemeFunctions f).rank x = k := by
  have : I.subschemeFunctions f = (FiniteLocallyFreeSheaf.pushforward (I.subschemeι ≫ f)).obj
      (𝟙_ (FiniteLocallyFreeSheaf I.subscheme)) :=
    ObjectProperty.FullSubcategory.ext ((Scheme.Hom.pushforwardStructureAlgebra_X _).trans
      (FiniteLocallyFreeSheaf.pushforward_obj_obj _ (𝟙_ (FiniteLocallyFreeSheaf I.subscheme))).symm)
  rw [this]
  exact (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply _ x).trans (hk x)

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
  -- `φ` is bijective, as its composite with the isomorphism `σ` is a linear isomorphism
  have hφ : Function.Bijective φ := by
    have hφσ : ⇑φ = ⇑(f.pushforwardSectionsLinearEquiv U.property) ∘ ⇑σ.symm :=
      funext fun y ↦ by rw [Function.comp_apply, he, RingEquiv.apply_symm_apply]
    rw [hφσ]
    exact (LinearEquiv.bijective _).comp σ.symm.bijective
  ext y
  obtain ⟨x, rfl⟩ := (f.pushforwardSectionsLinearEquiv U.property).surjective y
  rw [Submodule.restrictScalars_mem]
  nth_rw 1 [he]
  rw [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ hφ, ← hker]
  exact ⟨fun hx ↦ Submodule.mem_map_of_mem hx, fun ⟨x', hx', h⟩ ↦ LinearEquiv.injective _ h ▸ hx'⟩

/-- Over an affine open `U` of `X`, the ideal of `V(I) ×_X U` in `Y ×_X U` is the image of the
kernel of the point classified by restriction of functions over `U`. -/
theorem restrictScalars_ideal_comap_pullbackFst_eq_map_toSubmodule [IsAffineHom f] {k : ℕ}
    (hk : ∀ x, (I.subschemeι ≫ f).finrank x = k) (U : X.affineOpens) :
    ((I.comap (pullback.fst f U.property.fromSpec)).ideal
        ⟨⊤, isAffineOpen_top _⟩).restrictScalars Γ(X, U.val) =
      ((I.restrictFunctions f).grassmannianQuotientPoint (I.rank_subschemeFunctions f hk)
        U).toSubmodule.map (f.pushforwardSectionsLinearEquiv U.property).toLinearMap := by
  rw [restrictScalars_ideal_comap_pullbackFst,
    Scheme.Modules.Hom.toSubmodule_grassmannianQuotientPoint]

/-- **The classifying section of restriction of functions recovers the closed subscheme.** When
`f ∘ ι : V(I) ⟶ X` is finite locally free of constant rank `k`, the inverse image of the universal
quotient closed subscheme of `G(k, f_* 𝒪_Y) ×_X Y` along the morphism `Y ⟶ G(k, f_* 𝒪_Y) ×_X Y`
given by the classifying section of restriction of functions to `V(I)` is `I`. -/
theorem comap_grassmannianUniversalIdeal_grassmannianSection [IsAffineHom f] {k : ℕ}
    (hk : ∀ x, (I.subschemeι ≫ f).finrank x = k) :
    (f.grassmannianUniversalIdeal k).comap
      (pullback.lift (f ≫ (I.restrictFunctions f).grassmannianSection
        (I.rank_subschemeFunctions f hk)) (𝟙 Y) (by simp)) = I := by
  -- compare the two ideal sheaves on the charts `Y ×_X U` over the affine opens `U` of `X`, through
  -- `Spec (Γ(X, U) ⊗ H) ≅ Y ×_X U`
  have (U : X.affineOpens) : IsOpenImmersion U.property.fromSpec :=
    U.property.isOpenImmersion_fromSpec
  have hcov : ⨆ U : X.affineOpens, (pullback.fst f U.property.fromSpec).opensRange = ⊤ :=
    (iSup_congr (g := fun U : X.affineOpens ↦ f ⁻¹ᵁ U.val) fun U ↦ by
      rw [Scheme.Hom.opensRange_pullbackFst, U.property.opensRange_fromSpec]).trans
      (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top X))
  refine ext_of_comap_iSup_opensRange_eq_top
    (fun U : X.affineOpens ↦ pullback.fst f U.property.fromSpec) hcov fun U ↦ ?_
  let H := Γ(Limits.pullback f U.property.fromSpec, ⊤)
  let ψ : Γ(X, U.val) ⊗[Γ(X, U.val)] H ≃ₐ[Γ(X, U.val)] H := Algebra.TensorProduct.lid _ _
  have hψ : CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      H →ₐ[Γ(X, U.val)] Γ(X, U.val) ⊗[Γ(X, U.val)] H).toRingHom =
      ψ.toRingEquiv.symm.toCommRingCatIso.hom := by
    ext h
    simp [ψ]
  have : IsIso (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      H →ₐ[Γ(X, U.val)] Γ(X, U.val) ⊗[Γ(X, U.val)] H).toRingHom)) := by
    rw [hψ]
    infer_instance
  refine comap_injective_of_isIso (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      H →ₐ[Γ(X, U.val)] Γ(X, U.val) ⊗[Γ(X, U.val)] H).toRingHom) ≫
    (Limits.pullback f U.property.fromSpec).isoSpec.inv) ?_
  dsimp only
  rw [← comap_comp, ← comap_comp]
  refine (Scheme.Hom.comap_grassmannianUniversalIdeal_eq_ofIdealTop U
    ((I.restrictFunctions f).grassmannianQuotientPoint (I.rank_subschemeFunctions f hk) U
      |>.baseChange Γ(X, U.val)) _ ?_ (by simp)).trans ?_
  · -- the chart maps to the Grassmannian through the point classified over `U`
    simp only [Category.assoc, pullback.lift_fst]
    rw [pullback.condition_assoc, Scheme.Hom.isoSpec_inv_pullbackSnd_assoc f U.property,
      Scheme.Modules.Hom.fromSpec_grassmannianSection, ← Spec.map_comp_assoc]
    congr 2
    ext r
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  · rw [← IsAffineOpen.fromSpec_top, comap_SpecMap_fromSpec_eq_ofIdealTop]
    -- the image of the classified point is the extension of the ideal of `V(I) ×_X U`
    have h := toSubmodule_grassmannianCongr_baseChange_eq_restrictScalars_rightTensorIdeal
      Γ(X, U.val) _ _ _ (I.restrictScalars_ideal_comap_pullbackFst_eq_map_toSubmodule f hk U)
    rw [Ideal.rightTensorIdeal_def] at h
    refine congrArg (fun J : Ideal _ ↦ ofIdealTop (J.map (Scheme.ΓSpecIso _).inv.hom)) ?_
    exact (congrArg (fun S ↦ Ideal.span (SetLike.coe S)) h).trans (Ideal.span_eq _)

end AlgebraicGeometry.Scheme.IdealSheafData
