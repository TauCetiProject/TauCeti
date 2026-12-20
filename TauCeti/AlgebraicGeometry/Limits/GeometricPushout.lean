/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Pushout

import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Algebra.Category.Ring.Pullback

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

section SectionsAndUnits

open AlgebraicGeometry CategoryTheory

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

namespace AlgebraicGeometry.Scheme.Hom

/-- The map `u ↦ (f^* u, g^* u)` on global units. -/
def unitsPullbackProdHom (f : X ⟶ Z) (g : Y ⟶ Z) : Γ(Z, ⊤)ˣ →* Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ :=
  MonoidHom.prod (Units.map f.appTop.hom.toMonoidHom) (Units.map g.appTop.hom.toMonoidHom)

/-- The difference map `(uX, uY) ↦ i^* uX * (j^* uY)⁻¹` on global units. -/
def unitsDiffHom (i : W ⟶ X) (j : W ⟶ Y) : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ →* Γ(W, ⊤)ˣ :=
  (Units.map i.appTop.hom.toMonoidHom).coprod (Units.map j.appTop.hom.toMonoidHom)⁻¹

@[simp]
theorem unitsPullbackProdHom_apply (f : X ⟶ Z) (g : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) :
    unitsPullbackProdHom f g u =
      (Units.map f.appTop.hom.toMonoidHom u, Units.map g.appTop.hom.toMonoidHom u) := (rfl)

@[simp]
theorem unitsDiffHom_apply (i : W ⟶ X) (j : W ⟶ Y) (p : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ) :
    unitsDiffHom i j p =
      Units.map i.appTop.hom.toMonoidHom p.1 * (Units.map j.appTop.hom.toMonoidHom p.2)⁻¹ := (rfl)

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPushout

open AlgebraicGeometry.Scheme.Hom

/-- The global sections of a pushout form a pullback square of commutative rings. -/
theorem isPullback_appTop (h : IsPushout i j f g) :
    IsPullback f.appTop g.appTop i.appTop j.appTop :=
  (Scheme.Γ.map_isPullback h.op).flip

/-- Two global sections on `Z` with equal pullbacks to `X` and `Y` are equal. -/
theorem appTop_ext (h : IsPushout i j f g) {r₁ r₂ : Γ(Z, ⊤)}
    (hX : f.appTop r₁ = f.appTop r₂) (hY : g.appTop r₁ = g.appTop r₂) : r₁ = r₂ :=
  (h.isPullback_appTop.existsUnique_of_isPullback_commRingCat (f.appTop r₁) (g.appTop r₁) (by
    have := congrArg (fun k : W ⟶ Z ↦ k.appTop r₁) h.w
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this)).unique
    ⟨rfl, rfl⟩ ⟨hX.symm, hY.symm⟩

/-- Compatible global sections on `X` and `Y` glue uniquely to a global section on `Z`. -/
theorem existsUnique_section_top (h : IsPushout i j f g) (x : Γ(X, ⊤)) (y : Γ(Y, ⊤))
    (hxy : i.appTop x = j.appTop y) :
    ∃! r : Γ(Z, ⊤), f.appTop r = x ∧ g.appTop r = y :=
  h.isPullback_appTop.existsUnique_of_isPullback_commRingCat x y hxy

/-- Compatible global units on `X` and `Y` glue uniquely to a global unit on `Z`. -/
theorem existsUnique_unit_top (h : IsPushout i j f g) (x : Γ(X, ⊤)ˣ) (y : Γ(Y, ⊤)ˣ)
    (hxy : i.appTop x.val = j.appTop y.val) :
    ∃! r : Γ(Z, ⊤)ˣ, f.appTop r.val = x.val ∧ g.appTop r.val = y.val :=
  h.isPullback_appTop.existsUnique_unit_of_isPullback_commRingCat x y hxy

/-- The pullback map `Γ(Z, ⊤)ˣ → Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ` is injective. -/
theorem unitsPullbackProdHom_injective (h : IsPushout i j f g) :
    Function.Injective (unitsPullbackProdHom f g) := fun _ _ hu ↦
  Units.ext (h.appTop_ext (congrArg (fun p ↦ p.1.val) hu) (congrArg (fun p ↦ p.2.val) hu))

/-- A pair of global units on `X` and `Y` descends to `Z` if and only if they agree on `W`. -/
theorem mem_range_unitsPullbackProdHom_iff (h : IsPushout i j f g)
    (p : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ) :
    p ∈ Set.range (unitsPullbackProdHom f g) ↔ unitsDiffHom i j p = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp only [unitsPullbackProdHom_apply, unitsDiffHom_apply, mul_inv_eq_one]
    ext
    have := congrArg (fun k : W ⟶ Z ↦ k.appTop u.val) h.w
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this
  · intro hp
    rw [unitsDiffHom_apply, mul_inv_eq_one] at hp
    obtain ⟨u, ⟨huX, huY⟩, -⟩ := h.existsUnique_unit_top p.1 p.2 (congrArg Units.val hp)
    exact ⟨u, Prod.ext (Units.ext huX) (Units.ext huY)⟩

end CategoryTheory.IsPushout

end SectionsAndUnits
