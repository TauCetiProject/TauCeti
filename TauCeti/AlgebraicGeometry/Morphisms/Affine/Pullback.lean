/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Isomorphisms and cartesian squares of schemes affine over a base

Schemes affine over a base `S` are determined by their functions over the affine opens of `S`.
This file records two consequences. A morphism `f : X ⟶ Y` between schemes affine over `S` is an
isomorphism as soon as it is bijective on functions over every affine open of `S`
(`AlgebraicGeometry.isIso_of_forall_isIso_app_preimage`). A commutative square of schemes affine
over `S`, with `S` as its lower right corner, is cartesian as soon as the square of functions over
every affine open of `S` is a pushout of rings
(`CategoryTheory.IsPullback.of_forall_isPushout_app`). The converse of the second statement is
Mathlib's `AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen`.

## References

* A. Grothendieck, *EGA II*, §1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- An affine morphism `f : X ⟶ Y`, with `Y` affine over `S`, is an isomorphism if it is an
isomorphism on functions over the inverse image of every affine open of `S`. -/
theorem isIso_of_forall_isIso_app_preimage {S X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [IsAffineHom f] [IsAffineHom g] (h : ∀ U : S.affineOpens, IsIso (f.app (g ⁻¹ᵁ U))) :
    IsIso f := by
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun U : S.affineOpens ↦ g ⁻¹ᵁ U)
    (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))).mpr fun U ↦ ?_
  have hU : IsAffineOpen (g ⁻¹ᵁ U.val) := U.property.preimage g
  have : IsAffine (g ⁻¹ᵁ U.val).toScheme := hU
  have : IsAffine (f ⁻¹ᵁ g ⁻¹ᵁ U.val).toScheme := hU.preimage f
  -- Over the affine open `g ⁻¹ᵁ U`, the morphism `f` is `Spec` of its map on global functions.
  have : IsIso (f ∣_ g ⁻¹ᵁ U.val).appTop := by
    have : IsIso (f.app ((g ⁻¹ᵁ U.val).ι ''ᵁ ⊤)) := by
      rw [Scheme.Opens.ι_image_top]
      exact h U
    rw [Scheme.Hom.appTop, morphismRestrict_app]
    exact IsIso.comp_isIso' this (Functor.map_isIso _ _)
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (arrowIsoSpecΓOfIsAffine _)).mpr (inferInstanceAs (IsIso (Spec.map _)))

end AlgebraicGeometry

namespace CategoryTheory.IsPullback

/-- **Cartesian squares of schemes affine over a base.** A commutative square of affine morphisms
with lower right corner `S` is cartesian if, over every affine open `U` of `S`, the functions on
its upper left corner are the pushout of the functions on the two factors. -/
theorem of_forall_isPushout_app {S X Y P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} [IsAffineHom f] [IsAffineHom g] [IsAffineHom fst]
    (w : fst ≫ f = snd ≫ g)
    (h : ∀ U : S.affineOpens, IsPushout (f.app U) (g.app U) (fst.app (f ⁻¹ᵁ U))
      (snd.appLE (g ⁻¹ᵁ U) (fst ⁻¹ᵁ f ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, w]))) :
    IsPullback fst snd f g := by
  let l : P ⟶ pullback f g := pullback.lift fst snd w
  have hl : l ≫ pullback.fst f g = fst := pullback.lift_fst _ _ _
  have : IsAffineHom (pullback.fst f g) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback f g).flip ‹_›
  have : IsAffineHom (l ≫ pullback.fst f g) := hl ▸ ‹_›
  have : IsAffineHom l := .of_comp l (pullback.fst f g)
  suffices IsIso l from
    .of_iso_pullback ⟨w⟩ (asIso l) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  refine isIso_of_forall_isIso_app_preimage l (pullback.fst f g ≫ f) fun U ↦ ?_
  have hU : (pullback.fst f g ≫ f) ⁻¹ᵁ U.val =
      pullback.fst f g ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ pullback.snd f g ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← pullback.condition, inf_idem]
  -- The functions on `X ×_S Y` over `U` are a pushout as well, so `l` compares two pushouts.
  have hP := (isIso_pushoutSection_iff (IsPullback.of_hasPullback f g) le_rfl le_rfl hU).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ U.property (U.property.preimage g)
      (U.property.preimage f))
  have hQ := h U
  simp only [Scheme.Hom.app_eq_appLE] at hQ
  have hV : fst ⁻¹ᵁ f ⁻¹ᵁ U = l ⁻¹ᵁ (pullback.fst f g ≫ f) ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, reassoc_of% hl]
  have key : l.appLE ((pullback.fst f g ≫ f) ⁻¹ᵁ U) (fst ⁻¹ᵁ f ⁻¹ᵁ U) hV.le =
      (hP.isoIsPushout _ _ hQ).hom := by
    apply hP.hom_ext
    · rw [hP.inl_isoIsPushout_hom, Scheme.Hom.appLE_comp_appLE]
      exact Scheme.Hom.congr_appLE _ hl _ _ _ _
    · rw [hP.inr_isoIsPushout_hom, Scheme.Hom.appLE_comp_appLE]
      exact Scheme.Hom.congr_appLE _ (pullback.lift_snd _ _ _) _ _ _ _
  rw [Scheme.Hom.app_eq_appLE]
  exact (Scheme.Hom.appLE_congr l hV.le rfl hV fun φ ↦ IsIso φ).mp (key ▸ inferInstance)

end CategoryTheory.IsPullback
