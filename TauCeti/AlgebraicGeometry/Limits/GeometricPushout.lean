/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Pushout

import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Geometric pushouts of schemes

A commutative square of schemes

```
W ──i──▶ X
│        │
j        f
▼        ▼
Y ──g──▶ Z
```

is a *geometric pushout* (`TauCeti.AlgebraicGeometry.IsGeometricPushout`) when `Z` is glued from
`X` and `Y` along `W` both as a space and as a ringed space: the underlying square of topological
spaces is a pushout, and the structure sheaf of `Z` is the fibre product of the direct images of
the structure sheaves of `X`, `Y` and `W`, that is, for every open `U` of `Z` the square of section
rings over `U` and its inverse images is a pullback.

This is the notion of pushout produced by Ferrand's pinching construction, where `i` is a closed
immersion and `j` is finite. A geometric pushout is a pushout in the category of schemes
(`TauCeti.AlgebraicGeometry.IsGeometricPushout.isPushout`). Being a geometric pushout is local on
`Z`: the restriction of a geometric pushout over any open of `Z` is again one
(`TauCeti.AlgebraicGeometry.IsGeometricPushout.restrict`), and a square whose restrictions over the
members of an open cover of `Z` are geometric pushouts is one
(`TauCeti.AlgebraicGeometry.IsGeometricPushout.of_iSup_eq_top`). This is what allows a pinching to
be built by gluing affine pinchings over an open cover, and its affine charts to be recognized on
the glued scheme.

## Main declarations

* `CategoryTheory.CommSq.isPullback_app_of_isBasis`: for a commutative square of schemes, the
  section squares over all opens of `Z` are pullbacks once those over a basis of opens are.
* `CategoryTheory.CommSq.isPullback_appLE_iff`: the section square over `U`, written with opens
  equal to `U` and its inverse images.
* `TauCeti.AlgebraicGeometry.IsGeometricPushout`: the square is a pushout of topological spaces
  and of structure sheaves.
* `TauCeti.AlgebraicGeometry.IsGeometricPushout.isPushout`: a geometric pushout is a pushout of
  schemes.
* `TauCeti.AlgebraicGeometry.IsGeometricPushout.restrict`: the restriction of a geometric pushout
  over an open of `Z`.
* `TauCeti.AlgebraicGeometry.IsGeometricPushout.of_iSup_eq_top`: a square which is a geometric
  pushout over each member of an open cover of `Z` is a geometric pushout.

## References

* [D. Ferrand, *Conducteur, descente et pincement*][ferrand], §4.1 and Théorème 5.1.

[ferrand]: https://www.numdam.org/articles/10.24033/bsmf.2455/
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

namespace CategoryTheory.CommSq

/-! ### Section squares on a basis

The section squares of a commutative square of schemes over the opens of `Z` are the components
of one square of sheaves on `Z`: the structure sheaf of `Z`, the direct images of the structure
sheaves of `X` and `Y`, and the direct image of that of `W` along `i ≫ f`. A square of sheaves is
a pullback as soon as its components over a basis of opens are. -/

/-- The structure-sheaf map of `f`, as a map of sheaves on `Z`. -/
private def leftMap (f : X ⟶ Z) : Z.sheaf ⟶ (TopCat.Sheaf.pushforward _ f.base).obj X.sheaf :=
  ⟨f.c⟩

/-- The structure-sheaf map of `g`, as a map of sheaves on `Z`. -/
private def rightMap (g : Y ⟶ Z) : Z.sheaf ⟶ (TopCat.Sheaf.pushforward _ g.base).obj Y.sheaf :=
  ⟨g.c⟩

/-- The direct image along `f` of the structure-sheaf map of `i`. -/
private def leftOverlapMap (i : W ⟶ X) (f : X ⟶ Z) :
    (TopCat.Sheaf.pushforward _ f.base).obj X.sheaf ⟶
      (TopCat.Sheaf.pushforward _ f.base).obj ((TopCat.Sheaf.pushforward _ i.base).obj W.sheaf) :=
  (TopCat.Sheaf.pushforward _ f.base).map ⟨i.c⟩

-- These component equations isolate the pushforward and sheaf wrappers.
private theorem leftMap_app (U : Z.Opens) : (leftMap f).hom.app (Opposite.op U) = f.app U := rfl

private theorem rightMap_app (U : Z.Opens) : (rightMap g).hom.app (Opposite.op U) = g.app U := rfl

private theorem leftOverlapMap_app (U : Z.Opens) :
    (leftOverlapMap i f).hom.app (Opposite.op U) = i.app (f ⁻¹ᵁ U) := rfl

private theorem sheafSquare_comm (h : CommSq i j f g) :
    leftMap f ≫ leftOverlapMap i f = rightMap g ≫ h.rightSheafMap := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext ?_)
  funext U
  rw [TopCat.Sheaf.comp_app, TopCat.Sheaf.comp_app, leftMap_app, rightMap_app,
    leftOverlapMap_app, rightSheafMap_app]
  exact h.app_comp_app_eq_app_comp_appLE U.unop

/-- The section square of a commutative square of schemes over an open `U` of `Z`, written with
`Scheme.Hom.appLE` for opens equal to `U` and to its inverse images, is a pullback exactly when the
square written with `Scheme.Hom.app` is. -/
theorem isPullback_appLE_iff (h : CommSq i j f g) {U U' : Z.Opens} {U₁ : X.Opens}
    {U₂ : Y.Opens} {U₀ : W.Opens} (hU : U' = U) (h₁ : U₁ = f ⁻¹ᵁ U) (h₂ : U₂ = g ⁻¹ᵁ U)
    (h₀ : U₀ = i ⁻¹ᵁ f ⁻¹ᵁ U) :
    IsPullback (f.appLE U' U₁ (by subst hU h₁; exact le_rfl))
        (g.appLE U' U₂ (by subst hU h₂; exact le_rfl))
        (i.appLE U₁ U₀ (by subst h₁ h₀; exact le_rfl))
        (j.appLE U₂ U₀ (by subst h₂ h₀; exact (h.preimage_preimage_eq U).le)) ↔
      IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
        (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le) := by
  subst hU h₁ h₂ h₀
  simp only [Scheme.Hom.app_eq_appLE]

/-- **Section squares are pullbacks once they are on a basis.** For a commutative square of
schemes, if the square of section rings over each open of a basis of `Z` and its inverse images
is a pullback, then so is the square over every open of `Z`. -/
theorem isPullback_app_of_isBasis (h : CommSq i j f g) {ι : Type*} {B : ι → Z.Opens}
    (hB : Opens.IsBasis (Set.range B))
    (hsec : ∀ k, IsPullback (f.app (B k)) (g.app (B k)) (i.app (f ⁻¹ᵁ B k))
      (j.appLE (g ⁻¹ᵁ B k) (i ⁻¹ᵁ f ⁻¹ᵁ B k) (h.preimage_preimage_eq (B k)).le))
    (U : Z.Opens) :
    IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le) := by
  -- Evaluation at the basic opens jointly reflects isomorphisms of sheaves, hence pullbacks.
  let E (k : ι) := TopCat.Sheaf.forget CommRingCat Z ⋙
    (evaluation (Opens Z)ᵒᵖ CommRingCat).obj (Opposite.op (B k))
  have hE : JointlyReflectIsomorphisms E :=
    ⟨fun φ _ ↦ TopCat.Sheaf.isIso_iff_isIso_basis hB fun k ↦ (inferInstance : IsIso ((E k).map φ))⟩
  have hsq : IsPullback (leftMap f) (rightMap g) (leftOverlapMap i f) h.rightSheafMap := by
    refine .of_isLimit (hE.jointlyReflectsLimit
      (c := PullbackCone.mk (leftMap f) (rightMap g) h.sheafSquare_comm) fun k ↦ ?_)
    have : PreservesLimitsOfShape WalkingCospan
        ((evaluation (Opens Z)ᵒᵖ CommRingCat.{u}).obj (Opposite.op (B k))) := inferInstance
    refine (PullbackCone.isLimitMapConeEquiv _ (E k)).symm ?_
    have hk : IsPullback ((E k).map (leftMap f)) ((E k).map (rightMap g))
        ((E k).map (leftOverlapMap i f)) ((E k).map h.rightSheafMap) := by
      -- Forgetting the sheaf and evaluating at `B k` takes a morphism to its component.
      change IsPullback ((leftMap f).hom.app _) ((rightMap g).hom.app _)
        ((leftOverlapMap i f).hom.app _) (h.rightSheafMap.hom.app _)
      rw [leftMap_app, rightMap_app, leftOverlapMap_app, rightSheafMap_app]
      exact hsec k
    exact hk.isLimit
  have hU : IsPullback ((leftMap f).hom.app (Opposite.op U)) ((rightMap g).hom.app (Opposite.op U))
      ((leftOverlapMap i f).hom.app (Opposite.op U)) (h.rightSheafMap.hom.app (Opposite.op U)) :=
    (hsq.map (TopCat.Sheaf.forget CommRingCat _)).app (Opposite.op U)
  rwa [leftMap_app, rightMap_app, leftOverlapMap_app, rightSheafMap_app] at hU

end CategoryTheory.CommSq

namespace TauCeti.AlgebraicGeometry

/-- A commutative square of schemes `W ⟶ X`, `W ⟶ Y`, `X ⟶ Z`, `Y ⟶ Z` is a *geometric pushout*
when its underlying square of topological spaces is a pushout and, for every open `U` of `Z`, the
square of section rings over `U` and its inverse images in `X`, `Y` and `W` is a pullback. The
second condition says that the structure sheaf of `Z` is the fibre product of the direct images
of the structure sheaves of `X` and `Y` over that of `W`. -/
structure IsGeometricPushout (i : W ⟶ X) (j : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop
    extends CommSq i j f g where
  /-- The underlying square of topological spaces is a pushout. -/
  isPushout_base : IsPushout i.base j.base f.base g.base
  /-- The section rings over each open of `Z` and its inverse images form a pullback square. -/
  isPullback_app : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
    (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (toCommSq.preimage_preimage_eq U).le)

namespace IsGeometricPushout

/-- A geometric pushout of schemes is a pushout in the category of schemes. -/
theorem isPushout (h : IsGeometricPushout i j f g) : IsPushout i j f g :=
  h.toCommSq.isPushout_of_isPushout_base h.isPushout_base h.isPullback_app

/-- **Geometric pushouts restrict to opens.** Over an open `U` of `Z`, the restrictions of the
four morphisms of a geometric pushout to the inverse images of `U` form a geometric pushout. -/
theorem restrict (h : IsGeometricPushout i j f g) (U : Z.Opens) :
    IsGeometricPushout (i ∣_ f ⁻¹ᵁ U)
      (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le) (f ∣_ U) (g ∣_ U) where
  w := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
      Scheme.Hom.resLE_comp_ι_assoc, h.w]
  isPushout_base := by
    refine h.isPushout_base.of_isOpenEmbedding (ιW := (i ⁻¹ᵁ f ⁻¹ᵁ U).ι.base)
      (ιX := (f ⁻¹ᵁ U).ι.base) (ιY := (g ⁻¹ᵁ U).ι.base) (ιZ := U.ι.base)
      (by simp only [← Scheme.Hom.comp_base, morphismRestrict_ι])
      (by simp only [← Scheme.Hom.comp_base, Scheme.Hom.resLE_comp_ι])
      (by simp only [← Scheme.Hom.comp_base, morphismRestrict_ι])
      (by simp only [← Scheme.Hom.comp_base, morphismRestrict_ι])
      (f ⁻¹ᵁ U).ι.isOpenEmbedding (g ⁻¹ᵁ U).ι.isOpenEmbedding U.ι.isOpenEmbedding.injective
      ?_ ?_ ?_
    all_goals
      intro x hx
      simpa only [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage] using hx
  isPullback_app V := by
    simp only [morphismRestrict_app', Scheme.Hom.resLE_appLE]
    refine (h.isPullback_appLE_iff rfl ?_ ?_ ?_).mpr (h.isPullback_app _)
    · rw [image_morphismRestrict_preimage]
    · rw [image_morphismRestrict_preimage]
    · rw [image_morphismRestrict_preimage, image_morphismRestrict_preimage]

/-- **Geometric pushouts are local on the target.** A commutative square of schemes is a
geometric pushout if its restrictions over the members of an open cover of `Z` are. -/
theorem of_iSup_eq_top (h : CommSq i j f g) {κ : Type*} (U : κ → Z.Opens) (hU : ⨆ k, U k = ⊤)
    (hk : ∀ k, IsGeometricPushout (i ∣_ f ⁻¹ᵁ U k)
      (j.resLE (g ⁻¹ᵁ U k) (i ⁻¹ᵁ f ⁻¹ᵁ U k) (h.preimage_preimage_eq (U k)).le)
      (f ∣_ U k) (g ∣_ U k)) :
    IsGeometricPushout i j f g where
  toCommSq := h
  isPushout_base := by
    have hmem (z : Z) : ∃ k, z ∈ U k := Opens.mem_iSup.mp (by rw [hU]; trivial)
    refine IsPushout.of_isOpenEmbedding_cover
      (by rw [← Scheme.Hom.comp_base, h.w, Scheme.Hom.comp_base])
      (i' := fun k ↦ (i ∣_ f ⁻¹ᵁ U k).base)
      (j' := fun k ↦ (j.resLE (g ⁻¹ᵁ U k) (i ⁻¹ᵁ f ⁻¹ᵁ U k)
        (h.preimage_preimage_eq (U k)).le).base)
      (f' := fun k ↦ (f ∣_ U k).base) (g' := fun k ↦ (g ∣_ U k).base)
      (ιW := fun k ↦ (i ⁻¹ᵁ f ⁻¹ᵁ U k).ι.base) (ιX := fun k ↦ (f ⁻¹ᵁ U k).ι.base)
      (ιY := fun k ↦ (g ⁻¹ᵁ U k).ι.base) (ιZ := fun k ↦ (U k).ι.base)
      (fun k ↦ (hk k).isPushout_base)
      (fun k ↦ by simp only [← Scheme.Hom.comp_base, morphismRestrict_ι])
      (fun k ↦ by simp only [← Scheme.Hom.comp_base, Scheme.Hom.resLE_comp_ι])
      (fun k ↦ by simp only [← Scheme.Hom.comp_base, morphismRestrict_ι])
      (fun k ↦ by simp only [← Scheme.Hom.comp_base, morphismRestrict_ι])
      (fun k ↦ (U k).ι.isOpenEmbedding) ?_ ?_ fun z ↦ ?_
    · intro k x hx
      simpa only [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage] using hx
    · intro k y hy
      simpa only [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage] using hy
    · obtain ⟨k, hk⟩ := hmem z
      exact ⟨k, by rw [Scheme.Opens.range_ι]; exact hk⟩
  isPullback_app := by
    -- The opens contained in a member of the cover form a basis, on which the section squares
    -- are those of the restricted squares.
    let B : {V : Z.Opens // ∃ k, V ≤ U k} → Z.Opens := Subtype.val
    have hB : Opens.IsBasis (Set.range B) := by
      refine Opens.isBasis_iff_nbhd.mpr fun {V z} hz ↦ ?_
      obtain ⟨k, hk⟩ : ∃ k, z ∈ U k := Opens.mem_iSup.mp (by rw [hU]; trivial)
      exact ⟨V ⊓ U k, ⟨⟨V ⊓ U k, k, inf_le_right⟩, rfl⟩, ⟨hz, hk⟩, inf_le_left⟩
    refine h.isPullback_app_of_isBasis hB fun ⟨V, k, hVk⟩ ↦ ?_
    have hV : (U k).ι ''ᵁ ((U k).ι ⁻¹ᵁ V) = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hVk]
    have hres := (hk k).isPullback_app ((U k).ι ⁻¹ᵁ V)
    simp only [morphismRestrict_app', Scheme.Hom.resLE_appLE] at hres
    refine (h.isPullback_appLE_iff hV ?_ ?_ ?_).mp hres
    · rw [image_morphismRestrict_preimage, hV]
    · rw [image_morphismRestrict_preimage, hV]
    · rw [image_morphismRestrict_preimage, image_morphismRestrict_preimage, hV]

end IsGeometricPushout

end TauCeti.AlgebraicGeometry
