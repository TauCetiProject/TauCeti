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
* `TauCeti.AlgebraicGeometry.IsGeometricPushout.of_isPullback`: for a cartesian square, the
  geometric pushout property is independent of the choice of fibre product.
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

/-- A geometric pushout remains a geometric pushout after transporting its target by an
isomorphism. -/
theorem comp_isIso (h : IsGeometricPushout i j f g) {Z' : Scheme.{u}} (e : Z ⟶ Z') [IsIso e] :
    IsGeometricPushout i j (f ≫ e) (g ≫ e) where
  toCommSq := ⟨h.w_assoc e⟩
  isPushout_base := h.isPushout_base.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso e.base) (by simp) (by simp) (by simp) (by simp)
  isPullback_app U := by
    refine (h.isPullback_app (e ⁻¹ᵁ U)).of_iso (asIso (e.app U)).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [Scheme.Hom.comp_app]
    · simp [Scheme.Hom.comp_app]
    · simp
    · simp

/-- Replacing the common source of a geometric pushout by an isomorphic scheme
preserves the section-ring and topological conditions. -/
theorem precomp_isIso (h : IsGeometricPushout i j f g) {W' : Scheme.{u}} (e : W' ⟶ W)
    [IsIso e] : IsGeometricPushout (e ≫ i) (e ≫ j) f g where
  toCommSq := ⟨by rw [Category.assoc, h.w, Category.assoc]⟩
  isPushout_base := h.isPushout_base.of_iso (asIso e.base).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  isPullback_app U := by
    let E := asIso (e.app (i ⁻¹ᵁ f ⁻¹ᵁ U))
    refine (h.isPullback_app U).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      E ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp [E, Scheme.Hom.comp_app]
    · simp only [E, asIso_hom, Iso.refl_hom, Category.id_comp, Scheme.Hom.app_eq_appLE]
      -- The preimage under a composite is the iterated preimage by definition.
      exact Scheme.Hom.appLE_comp_appLE e j _ _ _ _ le_rfl

/-- A cartesian square with the same two maps into the target as a cartesian
geometric pushout is itself a geometric pushout. -/
theorem of_isPullback (h : IsGeometricPushout i j f g) (hc : IsPullback i j f g)
    {W' : Scheme.{u}} {i' : W' ⟶ X} {j' : W' ⟶ Y} (hc' : IsPullback i' j' f g) :
    IsGeometricPushout i' j' f g := by
  simpa only [IsPullback.isoIsPullback_hom_fst, IsPullback.isoIsPullback_hom_snd] using
    h.precomp_isIso (hc'.isoIsPullback _ _ hc).hom

/-- **Geometric pushouts restrict to opens.** Over an open `U` of `Z`, the restrictions of the
four morphisms of a geometric pushout to the inverse images of `U` form a geometric pushout. -/
theorem restrict (h : IsGeometricPushout i j f g) (U : Z.Opens) :
    IsGeometricPushout (i ∣_ f ⁻¹ᵁ U)
      (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le) (f ∣_ U) (g ∣_ U) where
  toCommSq := h.toCommSq.restrict U
  isPushout_base := h.isPushout_base.of_isOpenEmbedding
    (Scheme.Hom.base_comp_base_eq_base_comp_base (morphismRestrict_ι _ _))
    (Scheme.Hom.base_comp_base_eq_base_comp_base (Scheme.Hom.resLE_comp_ι _ _))
    (Scheme.Hom.base_comp_base_eq_base_comp_base (morphismRestrict_ι _ _))
    (Scheme.Hom.base_comp_base_eq_base_comp_base (morphismRestrict_ι _ _))
    (f ⁻¹ᵁ U).ι.isOpenEmbedding (g ⁻¹ᵁ U).ι.isOpenEmbedding U.ι.isOpenEmbedding.injective
    (fun _ hw ↦ i.mem_range_preimage_ι.mpr (f.mem_range_preimage_ι.mpr hw))
    (fun _ ↦ f.mem_range_preimage_ι.mpr) fun _ ↦ g.mem_range_preimage_ι.mpr
  isPullback_app _ := (h.toCommSq.isPullback_app_restrict_iff U rfl).mpr (h.isPullback_app _)

/-- **Geometric pushouts are local on the target.** A commutative square of schemes is a
geometric pushout if its restrictions over the members of an open cover of `Z` are. -/
theorem of_iSup_eq_top (h : CommSq i j f g) {κ : Type*} (U : κ → Z.Opens) (hU : ⨆ k, U k = ⊤)
    (hk : ∀ k, IsGeometricPushout (i ∣_ f ⁻¹ᵁ U k)
      (j.resLE (g ⁻¹ᵁ U k) (i ⁻¹ᵁ f ⁻¹ᵁ U k) (h.preimage_preimage_eq (U k)).le)
      (f ∣_ U k) (g ∣_ U k)) :
    IsGeometricPushout i j f g := by
  have hmem (z : Z) : ∃ k, z ∈ U k := Opens.mem_iSup.mp (by rw [hU]; trivial)
  refine { toCommSq := h, isPushout_base := ?_, isPullback_app := ?_ }
  · refine IsPushout.of_isOpenEmbedding_cover (Scheme.Hom.base_comp_base_eq_base_comp_base h.w)
      (fun k ↦ (hk k).isPushout_base)
      (fun k ↦ Scheme.Hom.base_comp_base_eq_base_comp_base (morphismRestrict_ι _ _))
      (fun k ↦ Scheme.Hom.base_comp_base_eq_base_comp_base (Scheme.Hom.resLE_comp_ι _ _))
      (fun k ↦ Scheme.Hom.base_comp_base_eq_base_comp_base (morphismRestrict_ι _ _))
      (fun k ↦ Scheme.Hom.base_comp_base_eq_base_comp_base (morphismRestrict_ι _ _))
      (fun k ↦ (U k).ι.isOpenEmbedding) (fun _ _ ↦ f.mem_range_preimage_ι.mpr)
      (fun _ _ ↦ g.mem_range_preimage_ι.mpr) fun z ↦ ?_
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
    exact (h.isPullback_app_restrict_iff (U k) hV).mp ((hk k).isPullback_app _)

end IsGeometricPushout

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry
namespace IsGeometricPushout

variable {W X Y Z W' X' Y' : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

private theorem appLE_square {P Q S T : Scheme.{u}}
    (a : P ⟶ Q) (b : Q ⟶ T) (c : P ⟶ S) (d : S ⟶ T)
    (h : a ≫ b = c ≫ d) (U : T.Opens) (V : Q.Opens) (V' : S.Opens) (L : P.Opens)
    (ha hb hc hd) :
    b.appLE U V hb ≫ a.appLE V L ha = d.appLE U V' hd ≫ c.appLE V' L hc := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact (show ∀ (m n : P ⟶ T), m = n → ∀ (hm hn), m.appLE U L hm = n.appLE U L hn from
    by rintro m _ rfl _ _; rfl) _ _ h _ _

/-- Replacing the three schemes over the base by isomorphic schemes preserves a
geometric pushout. The two compatibility conditions specify the transported arrows. -/
theorem of_isos_over (h : IsGeometricPushout i j f g)
    (e : W' ⟶ W) (a : X' ⟶ X) (b : Y' ⟶ Y) [IsIso e] [IsIso a] [IsIso b]
    {i' : W' ⟶ X'} {j' : W' ⟶ Y'} (hi : i' ≫ a = e ≫ i) (hj : j' ≫ b = e ≫ j) :
    IsGeometricPushout i' j' (a ≫ f) (b ≫ g) where
  toCommSq := ⟨by rw [← Category.assoc, hi, Category.assoc, h.w, ← Category.assoc, ← hj,
    Category.assoc]⟩
  isPushout_base := by
    refine h.isPushout_base.of_iso (asIso e.base).symm (asIso a.base).symm
      (asIso b.base).symm (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp only [Iso.symm_hom, asIso_inv]
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
      exact congrArg (fun m : W' ⟶ X ↦ m.base) hi.symm
    · simp only [Iso.symm_hom, asIso_inv]
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
      exact congrArg (fun m : W' ⟶ Y ↦ m.base) hj.symm
  isPullback_app U := by
    let A := asIso (a.app (f ⁻¹ᵁ U))
    let B := asIso (b.app (g ⁻¹ᵁ U))
    have he : i' ⁻¹ᵁ (a ≫ f) ⁻¹ᵁ U = e ⁻¹ᵁ i ⁻¹ᵁ f ⁻¹ᵁ U :=
      congrArg (fun m ↦ m ⁻¹ᵁ f ⁻¹ᵁ U) hi
    have : IsIso (e.appLE _ _ he.le) := by
      apply (Scheme.Hom.appLE_congr e _ rfl he fun φ ↦ IsIso φ).mpr
      rw [← Scheme.Hom.app_eq_appLE]
      infer_instance
    let E := asIso (e.appLE _ _ he.le)
    refine (h.isPullback_app U).of_iso (Iso.refl _) A B E ?_ ?_ ?_ ?_
    · simp [A, Scheme.Hom.comp_app]
    · simp [B, Scheme.Hom.comp_app]
    · simp only [E, A, asIso_hom, Scheme.Hom.app_eq_appLE]
      exact appLE_square e i i' a hi.symm _ _ _ _ _ _ _ _
    · simp only [E, B, asIso_hom, Scheme.Hom.app_eq_appLE]
      exact appLE_square e j j' b hj.symm _ _ _ _ _ _ _ _

end IsGeometricPushout

end TauCeti.AlgebraicGeometry
