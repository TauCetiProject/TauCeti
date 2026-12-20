/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Basic
public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout

import TauCeti.Algebra.Category.Ring.Pullback

/-!
# Recognizing geometric pushouts on affine charts

A square of affine schemes whose section rings form a pullback along a surjection
is a topological pushout. The affine Ferrand construction proves this for an explicit
ring fiber product; here the result is transported to a specified square.

More generally, for affine morphisms to a scheme and a closed immersion on the upper
edge, it suffices to check the section-ring pullback on affine opens of the target.
The resulting square is a geometric pushout, including the section-ring comparison
on every open. This criterion applies to conductor squares and to affine charts in
global pinching constructions.

## References

* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131
  (2003), §1.1 and Théorème 5.1.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace CategoryTheory.IsPullback

/-- A pullback square of rings along a surjection gives a pushout of the underlying
topological spaces of their spectra. -/
theorem isPushout_base_SpecMap_of_surjective
    {A B D C : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ D}
    {p : B ⟶ C} {q : D ⟶ C} (h : IsPullback f g p q)
    (hp : Function.Surjective p) :
    IsPushout (Spec.map p).base (Spec.map q).base
      (Spec.map f).base (Spec.map g).base := by
  let h' := RingHom.isPullback_pullback p.hom q.hom
  let e := h'.isoIsPullback _ _ h
  refine (p.hom.isPushout_base_SpecMap_pullback q.hom hp).of_iso'
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Scheme.forgetToTop.mapIso (Scheme.Spec.mapIso e.op)) (by simp) (by simp) ?_ ?_
  · have he : Spec.map (CommRingCat.ofHom (p.hom.pullbackFst q.hom)) =
        Spec.map f ≫ Spec.map e.hom := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (h'.isoIsPullback_hom_fst _ _ h).symm
    -- The functorial isomorphism has the same underlying map as the spectral map.
    convert congrArg (fun k : Spec B ⟶ _ ↦ k.base) he using 1 <;> rfl
  · have he : Spec.map (CommRingCat.ofHom (p.hom.pullbackSnd q.hom)) =
        Spec.map g ≫ Spec.map e.hom := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (h'.isoIsPullback_hom_snd _ _ h).symm
    -- The functorial isomorphism has the same underlying map as the spectral map.
    convert congrArg (fun k : Spec D ⟶ _ ↦ k.base) he using 1 <;> rfl

end CategoryTheory.IsPullback

namespace TauCeti.AlgebraicGeometry

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y}
  {f : X ⟶ Z} {g : Y ⟶ Z}

/-- For a square of affine schemes, a pullback square on global sections along a
surjection gives a pushout of the underlying topological spaces. -/
theorem isPushout_base_of_isAffine
    [IsAffine W] [IsAffine X] [IsAffine Y] [IsAffine Z]
    (hsec : IsPullback f.appTop g.appTop i.appTop j.appTop)
    (hi : Function.Surjective i.appTop) :
    IsPushout i.base j.base f.base g.base := by
  refine (hsec.isPushout_base_SpecMap_of_surjective hi).of_iso'
    (Scheme.forgetToTop.mapIso W.isoSpec) (Scheme.forgetToTop.mapIso X.isoSpec)
    (Scheme.forgetToTop.mapIso Y.isoSpec) (Scheme.forgetToTop.mapIso Z.isoSpec) ?_ ?_ ?_ ?_
  all_goals
    exact Scheme.Hom.base_comp_base_eq_base_comp_base (Scheme.isoSpec_hom_naturality _)

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y}
  {f : X ⟶ Z} {g : Y ⟶ Z}

/-- For affine morphisms `f` and `g` and a closed immersion `i`, the square is a
geometric pushout if its section rings form a pullback over every affine open of
the target. The section-ring conclusion holds over arbitrary opens. -/
theorem isGeometricPushout_of_isPullback_affineOpens (h : CommSq i j f g)
    [IsAffineHom f] [IsAffineHom g] [IsClosedImmersion i]
    (hsec : ∀ U : Z.affineOpens,
      IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
        (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le)) :
    TauCeti.AlgebraicGeometry.IsGeometricPushout i j f g := by
  have hsec' := h.isPullback_app_of_isBasis (B := fun U : Z.affineOpens ↦ U.val)
    (by simpa only [Subtype.range_coe] using Z.isBasis_affineOpens) hsec
  have hlocal (U : Z.affineOpens) :
      TauCeti.AlgebraicGeometry.IsGeometricPushout (i ∣_ f ⁻¹ᵁ U.val)
        (j.resLE (g ⁻¹ᵁ U.val) (i ⁻¹ᵁ f ⁻¹ᵁ U.val) (h.preimage_preimage_eq U).le)
        (f ∣_ U.val) (g ∣_ U.val) := by
    let : IsAffine U.val := U.property
    let : IsAffine (f ⁻¹ᵁ U.val) := U.property.preimage f
    let : IsAffine (g ⁻¹ᵁ U.val) := U.property.preimage g
    let : IsAffine (i ⁻¹ᵁ f ⁻¹ᵁ U.val) := (U.property.preimage f).preimage i
    have hs := (h.isPullback_app_restrict_iff U.val (V := ⊤)
      (by simp)).mpr (hsec U)
    simp only [Scheme.Hom.preimage_top] at hs
    have hsTop : IsPullback (f ∣_ U.val).appTop (g ∣_ U.val).appTop
        (i ∣_ f ⁻¹ᵁ U.val).appTop
        (j.resLE (g ⁻¹ᵁ U.val) (i ⁻¹ᵁ f ⁻¹ᵁ U.val)
          (h.preimage_preimage_eq U).le).appTop := by
      convert hs using 1
      exact (j.resLE (g ⁻¹ᵁ U.val) (i ⁻¹ᵁ f ⁻¹ᵁ U.val)
        (h.preimage_preimage_eq U).le).app_eq_appLE
    exact {
      toCommSq := h.restrict U.val
      isPushout_base := TauCeti.AlgebraicGeometry.isPushout_base_of_isAffine hsTop
        (IsClosedImmersion.isAffine_surjective_of_isAffine (i ∣_ f ⁻¹ᵁ U.val)).2
      isPullback_app := fun V ↦ (h.isPullback_app_restrict_iff U.val rfl).mpr (hsec' _) }
  exact TauCeti.AlgebraicGeometry.IsGeometricPushout.of_iSup_eq_top h
    (fun U : Z.affineOpens ↦ U.val) (iSup_affineOpens_eq_top Z) hlocal

end CategoryTheory.CommSq
