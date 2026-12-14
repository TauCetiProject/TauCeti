/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Pushout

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

/-- The maps of underlying spaces of two composites of schemes agree when the composites do. -/
private theorem base_comp_eq_base_comp {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D}
    {c : A ⟶ C} {d : C ⟶ D} (e : a ≫ b = c ≫ d) : a.base ≫ b.base = c.base ≫ d.base := by
  rw [← Scheme.Hom.comp_base, e, Scheme.Hom.comp_base]

/-- A point which a morphism `φ` maps into an open `U` lies in the open subscheme `φ ⁻¹ᵁ U`. -/
private theorem mem_range_preimage_ι {A B : Scheme.{u}} (φ : A ⟶ B) {U : B.Opens} {a : A}
    (ha : φ a ∈ Set.range U.ι.base) : a ∈ Set.range (φ ⁻¹ᵁ U).ι.base := by
  simpa only [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage] using ha

/-- The restrictions of a commutative square of schemes over an open `U` of `Z` form a
commutative square. -/
private theorem commSq_restrict (h : CommSq i j f g) (U : Z.Opens) :
    CommSq (i ∣_ f ⁻¹ᵁ U) (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le)
      (f ∣_ U) (g ∣_ U) where
  w := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
      Scheme.Hom.resLE_comp_ι_assoc, h.w]

/-- For an open `V` of the open subscheme `U` of `Z`, the section square over `V` of the
restriction of a commutative square over `U` is a pullback exactly when the section square of the
original square over the image `U'` of `V` in `Z` is. -/
private theorem isPullback_app_restrict_iff (h : CommSq i j f g) (U : Z.Opens)
    {V : U.toScheme.Opens} {U' : Z.Opens} (hV : U.ι ''ᵁ V = U') :
    IsPullback ((f ∣_ U).app V) ((g ∣_ U).app V) ((i ∣_ f ⁻¹ᵁ U).app ((f ∣_ U) ⁻¹ᵁ V))
        ((j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le).appLE
          ((g ∣_ U) ⁻¹ᵁ V) ((i ∣_ f ⁻¹ᵁ U) ⁻¹ᵁ (f ∣_ U) ⁻¹ᵁ V)
          ((commSq_restrict h U).preimage_preimage_eq V).le) ↔
      IsPullback (f.app U') (g.app U') (i.app (f ⁻¹ᵁ U'))
        (j.appLE (g ⁻¹ᵁ U') (i ⁻¹ᵁ f ⁻¹ᵁ U') (h.preimage_preimage_eq U').le) := by
  simp only [morphismRestrict_app', Scheme.Hom.resLE_appLE]
  refine h.isPullback_appLE_iff hV ?_ ?_ ?_
  · rw [image_morphismRestrict_preimage, hV]
  · rw [image_morphismRestrict_preimage, hV]
  · rw [image_morphismRestrict_preimage, image_morphismRestrict_preimage, hV]

/-- **Geometric pushouts restrict to opens.** Over an open `U` of `Z`, the restrictions of the
four morphisms of a geometric pushout to the inverse images of `U` form a geometric pushout. -/
theorem restrict (h : IsGeometricPushout i j f g) (U : Z.Opens) :
    IsGeometricPushout (i ∣_ f ⁻¹ᵁ U)
      (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le) (f ∣_ U) (g ∣_ U) where
  toCommSq := commSq_restrict h.toCommSq U
  isPushout_base := h.isPushout_base.of_isOpenEmbedding
    (base_comp_eq_base_comp (morphismRestrict_ι _ _))
    (base_comp_eq_base_comp (Scheme.Hom.resLE_comp_ι _ _))
    (base_comp_eq_base_comp (morphismRestrict_ι _ _))
    (base_comp_eq_base_comp (morphismRestrict_ι _ _))
    (f ⁻¹ᵁ U).ι.isOpenEmbedding (g ⁻¹ᵁ U).ι.isOpenEmbedding U.ι.isOpenEmbedding.injective
    (fun _ hw ↦ mem_range_preimage_ι i (mem_range_preimage_ι f hw))
    (fun _ ↦ mem_range_preimage_ι f) fun _ ↦ mem_range_preimage_ι g
  isPullback_app _ := (isPullback_app_restrict_iff h.toCommSq U rfl).mpr (h.isPullback_app _)

/-- **Geometric pushouts are local on the target.** A commutative square of schemes is a
geometric pushout if its restrictions over the members of an open cover of `Z` are. -/
theorem of_iSup_eq_top (h : CommSq i j f g) {κ : Type*} (U : κ → Z.Opens) (hU : ⨆ k, U k = ⊤)
    (hk : ∀ k, IsGeometricPushout (i ∣_ f ⁻¹ᵁ U k)
      (j.resLE (g ⁻¹ᵁ U k) (i ⁻¹ᵁ f ⁻¹ᵁ U k) (h.preimage_preimage_eq (U k)).le)
      (f ∣_ U k) (g ∣_ U k)) :
    IsGeometricPushout i j f g := by
  have hmem (z : Z) : ∃ k, z ∈ U k := Opens.mem_iSup.mp (by rw [hU]; trivial)
  refine { toCommSq := h, isPushout_base := ?_, isPullback_app := ?_ }
  · refine IsPushout.of_isOpenEmbedding_cover (base_comp_eq_base_comp h.w)
      (fun k ↦ (hk k).isPushout_base)
      (fun k ↦ base_comp_eq_base_comp (morphismRestrict_ι _ _))
      (fun k ↦ base_comp_eq_base_comp (Scheme.Hom.resLE_comp_ι _ _))
      (fun k ↦ base_comp_eq_base_comp (morphismRestrict_ι _ _))
      (fun k ↦ base_comp_eq_base_comp (morphismRestrict_ι _ _))
      (fun k ↦ (U k).ι.isOpenEmbedding) (fun _ _ ↦ mem_range_preimage_ι f)
      (fun _ _ ↦ mem_range_preimage_ι g) fun z ↦ ?_
    obtain ⟨k, hk⟩ := hmem z
    exact ⟨k, by rw [Scheme.Opens.range_ι]; exact hk⟩
  · -- The opens contained in a member of the cover form a basis, on which the section squares
    -- are those of the restricted squares.
    let B : {V : Z.Opens // ∃ k, V ≤ U k} → Z.Opens := Subtype.val
    have hB : Opens.IsBasis (Set.range B) := by
      refine Opens.isBasis_iff_nbhd.mpr fun {V z} hz ↦ ?_
      obtain ⟨k, hk⟩ := hmem z
      exact ⟨V ⊓ U k, ⟨⟨V ⊓ U k, k, inf_le_right⟩, rfl⟩, ⟨hz, hk⟩, inf_le_left⟩
    refine h.isPullback_app_of_isBasis hB fun ⟨V, k, hVk⟩ ↦ ?_
    have hV : (U k).ι ''ᵁ ((U k).ι ⁻¹ᵁ V) = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hVk]
    exact (isPullback_app_restrict_iff h (U k) hV).mp ((hk k).isPullback_app _)

end IsGeometricPushout

end TauCeti.AlgebraicGeometry
