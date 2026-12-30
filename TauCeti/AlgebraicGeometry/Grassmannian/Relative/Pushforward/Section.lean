/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Quotient
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Subscheme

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
image of the kernel of restriction of functions over `U`
(`AlgebraicGeometry.Scheme.IdealSheafData.restrictScalars_ideal_comap_pullbackFst`), which is the
kernel of the point of the Grassmannian classified over `U`. Comparing the two ideal sheaves on
these affine charts proves the recovery theorem.

## Main results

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
