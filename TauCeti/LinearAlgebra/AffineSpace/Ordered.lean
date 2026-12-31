/-
Copyright (c) 2026 The Tau Ceti contributors, Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signs of affine functions on intervals and half-spaces

An affine function `g` on a linearly ordered field, positive at `a`, stays positive on `[a, b]`
until its first zero, and vanishes there only
(`AffineMap.exists_forall_pos_iff_lt_of_pos`). Similarly, `AffineMap.lineMap u v` stays
nonnegative at the endpoints of an interval containing a positive interior point whenever it has no
zeros on the open interval
(`AffineMap.lineMap_nonneg_endpoints_of_pos_of_forall_ne_zero`), and `[0, 1]` can be subdivided
at the zeros of finitely many linear functionals along a segment starting outside their kernels
(`AffineMap.exists_orderEmbedding_fin_forall_lineMap_ne_zero`).

Finitely many affine functions of a nonnegative parameter, all initially positive and at least
one decreasing, have a common positive exit parameter. All functions are nonnegative exactly
up to that parameter and strictly positive exactly before it. The proof uses
`Finset.exists_min_image` on the times at which decreasing functions vanish.

Along a segment `t ↦ lineMap a b t` of the line, the sign at `t ∈ (0, 1]` is the sign of `b` once
the sign of `a` is `0` or the sign of `b` (`AffineMap.sign_lineMap_eq_sign_right`). Conversely, a
constant sign `σ` on `(0, 1]` forces the sign of `a` to be `0` or `σ`
(`AffineMap.sign_eq_zero_or_of_forall_sign_lineMap`), and a segment with no zero on `[s, t]` has
the same sign at `s` and `t` (`AffineMap.sign_lineMap_eq_of_forall_ne_zero`).

## Main results

* `AffineMap.exists_forall_pos_iff_lt_of_pos`: the threshold `z > a` such that, on `[a, b]`, an
  affine function positive at `a` is positive exactly before `z` and vanishes exactly at `z`.
* `AffineMap.lineMap_nonneg_left_of_pos_of_forall_ne_zero` and
  `AffineMap.lineMap_nonneg_endpoints_of_pos_of_forall_ne_zero`: sign preservation on an open
  interval `(a, b)` for `AffineMap.lineMap u v` when it is positive at an interior point and never
  vanishes on `(a, b)`.
* `AffineMap.exists_orderEmbedding_fin_forall_lineMap_ne_zero`: subdivide `[0, 1]` at the
  crossing times where any functional in a finite family vanishes along `AffineMap.lineMap p q`.
* `Finset.exists_pos_forall_nonneg_add_mul_iff`: the positive exit parameter for a finite
  family of initially positive affine functions, at least one of which decreases.
* `AffineMap.exists_lineMap_eq_of_lt` and `AffineMap.exists_lineMap_eq_of_gt`: an affine
  functional taking values strictly on opposite sides of `c` attains `c` at an interior parameter.
* `Convex.exists_lineMap_mem_inter_hyperplane`: in a convex set, that crossing point lies in the
  set.

A complementary affine slice through a facet of `P` meets the closed inward half-space
inside `affineSpan 𝕜 P` in a ray (`AffineMap.exists_lineMap_iff_halfSpace`).
This result is adapted from
`Mei/Geometry/Convex/Polyhedron/Face/Local.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright: Mei contributors.

The finite-family theorem is adapted from `Mei/Algebra/Order/Field/Finite.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `97304cc1bd51a202db1a705709fb4763f61e190a` (Apache 2.0).
-/

public section

open Set

namespace AffineMap

/-- At an interior parameter, an affine map into the line takes a value strictly between
its increasing endpoint values. -/
theorem apply_lineMap_mem_Ioo {k V P : Type*} [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]
    (f : P →ᵃ[k] k) {x y : P} {t : k} (ht : t ∈ Set.Ioo 0 1) (hxy : f x < f y) :
    f (lineMap x y t) ∈ Set.Ioo (f x) (f y) := by
  rw [f.apply_lineMap]
  simpa only [openSegment_eq_Ioo hxy] using lineMap_mem_openSegment k (f x) (f y) ht

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]

/-- **The first zero of an affine function.** If an affine function `g` on the line is positive
at `a < b`, there is a threshold `z > a`, lying in `(a, b]` exactly when `g b ≤ 0`, such that on
`[a, b]` the function is positive exactly before `z` and vanishes exactly at `z`. -/
theorem exists_forall_pos_iff_lt_of_pos (g : k →ᵃ[k] k) {a b : k} (hab : a < b) (hg : 0 < g a) :
    ∃ z, a < z ∧ (z ≤ b ↔ g b ≤ 0) ∧ ∀ s ∈ Icc a b, (0 < g s ↔ s < z) ∧ (g s = 0 ↔ s = z) := by
  -- `g` has constant slope `m`.
  obtain ⟨m, hgs⟩ : ∃ m, ∀ s, g s = g a + (s - a) * m :=
    ⟨g 1 - g 0, fun s ↦ by rw [g.apply_eq_add_mul_sub s, g.apply_eq_add_mul_sub a]; ring⟩
  rcases lt_or_ge m 0 with hm | hm
  · -- `g s = m * (s - z)` with `z = a - g a / m`.
    have hlin (s : k) : g s = m * (s - (a - g a / m)) := by
      have hm0 : m ≠ 0 := hm.ne
      rw [hgs s]
      field_simp
      ring
    refine ⟨a - g a / m, by linarith [div_neg_of_pos_of_neg hg hm], ?_, fun s _ ↦ ?_⟩
    · rw [hlin b]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · rw [hlin s, mul_eq_zero, sub_eq_zero, or_iff_right hm.ne]
      exact ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩, Iff.rfl⟩
  · -- `g` does not decrease, so it stays positive.
    have hpos {s : k} (hs : a ≤ s) : 0 < g s := by
      rw [hgs]
      exact add_pos_of_pos_of_nonneg hg (mul_nonneg (sub_nonneg.2 hs) hm)
    refine ⟨b + 1, by linarith, ⟨fun h ↦ by linarith, fun h ↦ ?_⟩, fun s hs ↦ ?_⟩
    · exact absurd h (not_le.2 (hpos hab.le))
    · exact ⟨⟨fun _ ↦ by linarith [hs.2], fun _ ↦ hpos hs.1⟩,
        ⟨fun h ↦ ((hpos hs.1).ne' h).elim, fun h ↦ by linarith [hs.2]⟩⟩

/-- One-sided affine sign preservation at the left endpoint of `(a, m]` for
`AffineMap.lineMap u v`. -/
theorem lineMap_nonneg_left_of_pos_of_forall_ne_zero {a m u v : k} (ham : a < m)
    (hm : 0 < lineMap u v m) (hno : ∀ t ∈ Ioo a m, lineMap u v t ≠ 0) :
    0 ≤ lineMap u v a := by
  by_contra! hlt
  have hmem : (0 : k) ∈ (lineMap u v) '' openSegment k a m := by
    rw [image_openSegment, openSegment_eq_Ioo (hlt.trans hm)]
    exact ⟨hlt, hm⟩
  obtain ⟨t, ht, hzero⟩ := hmem
  rw [openSegment_eq_Ioo ham] at ht
  exact hno t ht hzero

/-- Affine sign preservation for `AffineMap.lineMap u v`: if `lineMap u v` is strictly positive at
an interior point `m ∈ (a, b)` and never vanishes on `(a, b)`, then `0 ≤ lineMap u v a` and
`0 ≤ lineMap u v b`. -/
theorem lineMap_nonneg_endpoints_of_pos_of_forall_ne_zero {a m b u v : k} (ham : a < m)
    (hmb : m < b) (hm : 0 < lineMap u v m) (hno : ∀ t ∈ Ioo a b, lineMap u v t ≠ 0) :
    0 ≤ lineMap u v a ∧ 0 ≤ lineMap u v b := by
  refine ⟨lineMap_nonneg_left_of_pos_of_forall_ne_zero ham hm
    fun t ht ↦ hno t ⟨ht.1, ht.2.trans hmb⟩, ?_⟩
  rw [← lineMap_apply_one_sub v u b]
  refine lineMap_nonneg_left_of_pos_of_forall_ne_zero (sub_lt_sub_left hmb 1)
    (by rwa [lineMap_apply_one_sub]) fun t ht ↦ ?_
  rw [← lineMap_apply_one_sub u v t]
  exact hno (1 - t) ⟨ham.trans (by linarith [ht.2]), by linarith [ht.1]⟩

/-- Subdivide `[0, 1]` at the crossing times where any functional in `Φ` vanishes along the
segment `AffineMap.lineMap p q`. -/
theorem exists_orderEmbedding_fin_forall_lineMap_ne_zero {V : Type*} [AddCommGroup V] [Module k V]
    (Φ : Finset (V →ₗ[k] k)) {p q : V} (hp : ∀ φ ∈ Φ, φ p ≠ 0) :
    ∃ (m : ℕ) (c : Fin (m + 2) ↪o k),
      c 0 = 0 ∧ c (Fin.last (m + 1)) = 1 ∧ (∀ j, 0 ≤ c j ∧ c j ≤ 1) ∧
      ∀ (j : Fin (m + 1)) (t : k), t ∈ Ioo (c j.castSucc) (c j.succ) →
        ∀ φ ∈ Φ, φ (lineMap p q t) ≠ 0 := by
  classical
  let crossTimes : Finset k :=
    ((Φ.filter fun φ => φ p ≠ φ q).image fun φ => φ p / (φ p - φ q)).filter
      fun t => 0 < t ∧ t < 1
  let nodes : Finset k := insert 0 (insert 1 crossTimes)
  have h0_mem : (0 : k) ∈ nodes := Finset.mem_insert_self _ _
  have h1_mem : (1 : k) ∈ nodes := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hnodes_card : 2 ≤ nodes.card := by
    have h01 : ({0, 1} : Finset k).card = 2 := Finset.card_pair zero_ne_one
    exact h01 ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨h0_mem, Finset.singleton_subset_iff.mpr h1_mem⟩)
  let m : ℕ := nodes.card - 2
  have hm_eq : nodes.card = m + 2 := by omega
  let c : Fin (m + 2) ↪o k := nodes.orderEmbOfFin hm_eq
  have hrange : (nodes : Set k) = Set.range c := (Finset.range_orderEmbOfFin nodes hm_eq).symm
  have hc_mem : ∀ j, c j ∈ nodes := fun j => Finset.orderEmbOfFin_mem nodes hm_eq j
  have hc_bounds : ∀ t ∈ nodes, 0 ≤ t ∧ t ≤ 1 := fun t ht => by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp ht' with rfl | ht''
      · exact ⟨zero_le_one, le_rfl⟩
      · have := (Finset.mem_filter.mp ht'').right; exact ⟨this.left.le, this.right.le⟩
  refine ⟨m, c, ?_, ?_, fun j => hc_bounds _ (hc_mem j), fun j t ht φ hφ hzero => ?_⟩
  · obtain ⟨j, hj⟩ := hrange ▸ Finset.mem_coe.mpr h0_mem
    exact le_antisymm (hj ▸ c.monotone (Fin.zero_le j)) (hc_bounds _ (hc_mem 0)).left
  · obtain ⟨j, hj⟩ := hrange ▸ Finset.mem_coe.mpr h1_mem
    exact le_antisymm (hc_bounds _ (hc_mem _)).right (hj ▸ c.monotone (Fin.le_last j))
  · have ht0 : 0 < t := lt_of_le_of_lt (hc_bounds _ (hc_mem j.castSucc)).left ht.left
    have ht1 : t < 1 := lt_of_lt_of_le ht.right (hc_bounds _ (hc_mem j.succ)).right
    have hlin : (1 - t) * φ p + t * φ q = 0 := by
      simpa [lineMap_apply_module, map_add, map_smul, smul_eq_mul] using hzero
    have hne : φ p ≠ φ q := fun heq => hp φ hφ (by rw [heq] at hlin; linarith)
    have hteq : t = φ p / (φ p - φ q) := by
      have hsub : φ p - φ q ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub]; linarith
    have ht_node : t ∈ nodes := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨φ, Finset.mem_filter.mpr ⟨hφ, hne⟩, hteq.symm⟩, ht0, ht1⟩))
    obtain ⟨i, hi⟩ := hrange ▸ Finset.mem_coe.mpr ht_node
    have h1 : (j : ℕ) < (i : ℕ) := c.lt_iff_lt.mp (hi.symm ▸ ht.left)
    have h2 : (i : ℕ) < (j : ℕ) + 1 := c.lt_iff_lt.mp (hi.symm ▸ ht.right)
    omega

/-- On the segment from `a` to `b`, the points other than `a` have the sign of `b`, provided the
sign of `a` is `0` or the sign of `b`. -/
theorem sign_lineMap_eq_sign_right {a b t : k}
    (h : SignType.sign a = 0 ∨ SignType.sign a = SignType.sign b) (ht : t ∈ Ioc 0 1) :
    SignType.sign (lineMap a b t) = SignType.sign b := by
  obtain ⟨ht0, ht1⟩ := ht
  rw [lineMap_apply_ring']
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [sign_neg hb, sign_neg (by nlinarith)]
  · simp [sign_neg ha, hb] at h
  · simp [sign_neg ha, sign_pos hb] at h
  · rw [sign_neg hb, sign_neg (by simp [ha]; nlinarith)]
  · simp [ha, hb]
  · rw [sign_pos hb, sign_pos (by simp [ha]; nlinarith)]
  · simp [sign_pos ha, sign_neg hb] at h
  · simp [sign_pos ha, hb] at h
  · rw [sign_pos hb, sign_pos (by nlinarith)]

/-- An affine function with the same strict sign at both endpoints stays nonzero
throughout the closed segment. -/
theorem apply_lineMap_ne_zero_of_mul_pos {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]
    (f : P →ᵃ[k] k) {v w : P} {t : k} (hvw : 0 < f v * f w) (ht : t ∈ Icc 0 1) :
    f (lineMap v w t) ≠ 0 := by
  rw [f.apply_lineMap, lineMap_apply_ring']
  refine left_ne_zero_of_mul (b := f v) (ne_of_gt ?_)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [mul_self_pos.mpr (left_ne_zero_of_mul hvw.ne')]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (mul_self_nonneg (f v)), mul_pos ht0 hvw]

/-- A segment which vanishes nowhere between the parameters `s ≤ t` has the same sign at both
ends. -/
theorem sign_lineMap_eq_of_forall_ne_zero {a b s t : k} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, lineMap a b r ≠ 0) :
    SignType.sign (lineMap a b s) = SignType.sign (lineMap a b t) := by
  have hs := h s (left_mem_Icc.mpr hst)
  have ht := h t (right_mem_Icc.mpr hst)
  -- When the signs at `s` and `t` differ, the segment vanishes at `a / (a - b) ∈ [s, t]`.
  have hzero (hab : a - b ≠ 0) : lineMap a b (a / (a - b)) = 0 := by
    rw [lineMap_apply_ring']
    field_simp
    ring
  simp only [lineMap_apply_ring'] at hs ht ⊢
  rcases hs.lt_or_gt with hs' | hs' <;> rcases ht.lt_or_gt with ht' | ht'
  · rw [sign_neg hs', sign_neg ht']
  · have hab : a - b < 0 := by nlinarith
    refine absurd (hzero hab.ne) (h _ ⟨?_, ?_⟩)
    · rw [le_div_iff_of_neg hab]; nlinarith
    · rw [div_le_iff_of_neg hab]; nlinarith
  · have hab : 0 < a - b := by nlinarith
    refine absurd (hzero hab.ne') (h _ ⟨?_, ?_⟩)
    · rw [le_div_iff₀ hab]; nlinarith
    · rw [div_le_iff₀ hab]; nlinarith
  · rw [sign_pos hs', sign_pos ht']

/-- If the points of the segment from `a` to `b` other than `a` all have the sign `σ`, the sign
of `a` is `0` or `σ`. -/
theorem sign_eq_zero_or_of_forall_sign_lineMap {a b : k} {σ : SignType}
    (h : ∀ t ∈ Ioc (0 : k) 1, SignType.sign (lineMap a b t) = σ) :
    SignType.sign a = 0 ∨ SignType.sign a = σ := by
  have h1 := h 1 ⟨one_pos, le_rfl⟩
  rw [lineMap_apply_one] at h1
  subst h1
  -- If `a ≠ 0` and `b` does not have the sign of `a`, the point at parameter
  -- `a / (2 (a - b)) ∈ (0, 1]` has value `a / 2`, of the sign of `a`.
  have hmid (hab : a - b ≠ 0) : lineMap a b (a / (2 * (a - b))) = a / 2 := by
    rw [lineMap_apply_ring']
    field_simp
    ring
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases lt_or_ge b 0 with hb | hb
    · exact Or.inr (by rw [sign_neg ha, sign_neg hb])
    · have hab : a - b < 0 := by linarith
      have ht := h _ ⟨div_pos_of_neg_of_neg ha (by linarith),
        (div_le_one_of_neg (show 2 * (a - b) < 0 by linarith)).mpr (by linarith)⟩
      rw [hmid hab.ne, sign_neg (by linarith)] at ht
      exact absurd (sign_eq_neg_one_iff.mp ht.symm) hb.not_gt
  · exact Or.inl (by simp [ha])
  · rcases le_or_gt b 0 with hb | hb
    · have hab : 0 < a - b := by linarith
      have ht := h _ ⟨div_pos ha (by linarith),
        (div_le_one (show 0 < 2 * (a - b) by linarith)).mpr (by linarith)⟩
      rw [hmid hab.ne', sign_pos (by linarith)] at ht
      exact absurd (sign_eq_one_iff.mp ht.symm) hb.not_gt
    · exact Or.inr (by rw [sign_pos ha, sign_pos hb])


/-- An affine functional taking values strictly below and strictly above `c` at `x` and `y`
attains `c` at an interior parameter of the line from `x` to `y`. -/
theorem exists_lineMap_eq_of_lt {k V P : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] (f : P →ᵃ[k] k) {x y : P} {c : k}
    (hx : f x < c) (hy : c < f y) :
    ∃ t ∈ Ioo (0 : k) 1, f (lineMap x y t) = c := by
  have h : c ∈ Ioo (f x) (f y) := ⟨hx, hy⟩
  rw [← openSegment_eq_Ioo (hx.trans hy), openSegment_eq_image_lineMap] at h
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, (f.apply_lineMap x y t).trans h⟩

/-- An affine functional taking values strictly above and strictly below `c` at `x` and `y`
attains `c` at an interior parameter of the line from `x` to `y`. -/
theorem exists_lineMap_eq_of_gt {k V P : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] (f : P →ᵃ[k] k) {x y : P} {c : k}
    (hx : c < f x) (hy : f y < c) :
    ∃ t ∈ Ioo (0 : k) 1, f (lineMap x y t) = c := by
  obtain ⟨t, ht, hft⟩ := f.exists_lineMap_eq_of_lt hy hx
  refine ⟨1 - t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, ?_⟩
  rwa [lineMap_apply_one_sub]

end AffineMap

namespace Convex

/-- In a convex set `S`, the segment from a point where an affine functional is strictly above
`c` to a point where it is strictly below `c` meets `S ∩ {z | f z = c}` at an interior
parameter. -/
theorem exists_lineMap_mem_inter_hyperplane {k V : Type*} [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] {S : Set V} (hS : Convex k S)
    (f : V →ᵃ[k] k) {x y : V} {c : k} (hx : x ∈ S) (hy : y ∈ S) (hfx : c < f x)
    (hfy : f y < c) :
    ∃ t ∈ Ioo (0 : k) 1, AffineMap.lineMap x y t ∈ S ∩ {z | f z = c} := by
  obtain ⟨t, ht, hft⟩ := f.exists_lineMap_eq_of_gt hfx hfy
  exact ⟨t, ht, hS.lineMap_mem hx hy ⟨ht.1.le, ht.2.le⟩, hft⟩

end Convex

namespace AffineMap

open Submodule

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup V] [Module 𝕜 V] {P F : Set V}

private theorem exists_projected_inward (g : V →ᵃ[𝕜] 𝕜) {p : V} (hp : p ∈ P)
    (hlin : ∀ y, g.linear (y - p) = g y)
    (hbound : ∀ x ∈ P, g x ≤ 0) (hface : F = {x ∈ P | g x = 0})
    (hker : vectorSpan 𝕜 F = vectorSpan 𝕜 P ⊓ g.linear.ker)
    (hne : F ≠ P) {T : Submodule 𝕜 V} (hT : IsCompl (vectorSpan 𝕜 F) T) :
    ∃ u ∈ T ⊓ vectorSpan 𝕜 P, g.linear u < 0 := by
  have hFP : F ⊆ P := fun _ hx => (hface ▸ hx).1
  obtain ⟨x, hx, hxF⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hFP hne)
  have hgx : g x < 0 := lt_of_le_of_ne (hbound x hx) fun he => hxF (hface ▸ ⟨hx, he⟩)
  obtain ⟨a, u, hau, -⟩ := (vectorSpan 𝕜 F).existsUnique_add_of_isCompl hT (x - p)
  have ha := LinearMap.mem_ker.mp (hker ▸ a.property : (a : V) ∈
    vectorSpan 𝕜 P ⊓ g.linear.ker).2
  have hd : (u : V) = x - p - a := by rw [← hau, add_sub_cancel_left]
  refine ⟨u, ⟨u.property, ?_⟩, ?_⟩
  · rw [hd]
    exact sub_mem (vsub_mem_vectorSpan 𝕜 hx hp) (vectorSpan_mono 𝕜 hFP a.property)
  · have hga := congrArg g.linear hau
    rw [map_add, ha, zero_add] at hga
    rwa [hga, hlin]

variable [IsStrictOrderedRing 𝕜]

/-- A complementary affine slice through a point of a facet of `P` meets the closed inward
half-space inside `affineSpan 𝕜 P` in a ray. Strictly positive parameters of the ray avoid
the facet. -/
theorem exists_lineMap_iff_halfSpace (g : V →ᵃ[𝕜] 𝕜)
    (hg : ∀ x ∈ P, g x ≤ 0) (hface : F = {x ∈ P | g x = 0})
    (hker : vectorSpan 𝕜 F = vectorSpan 𝕜 P ⊓ g.linear.ker)
    (hne : F ≠ P) {p : V} (hpF : p ∈ F) {A : AffineSubspace 𝕜 V}
    (hpA : p ∈ A) (hA : IsCompl (vectorSpan 𝕜 F) A.direction) :
    ∃ q ∈ A, q ≠ p ∧ (∀ t : 𝕜, 0 < t → AffineMap.lineMap p q t ∉ F) ∧
      ∀ y ∈ A, (y ∈ affineSpan 𝕜 P ∧ g y ≤ 0) ↔
        ∃ t : 𝕜, 0 ≤ t ∧ AffineMap.lineMap p q t = y := by
  have ⟨hp, hgp⟩ := hface ▸ hpF
  have hpP := subset_affineSpan 𝕜 P hp
  have hlin (y : V) : g.linear (y - p) = g y := by
    simpa only [vsub_eq_sub, hgp, sub_zero] using g.linear_apply_vsub y p
  obtain ⟨u, hu, hlu⟩ := exists_projected_inward g hp hlin hg hface hker hne hA
  have hval (t : 𝕜) : g (AffineMap.lineMap p (u + p) t) = t * g.linear u := by
    rw [← hlin, AffineMap.lineMap_apply_module', add_sub_cancel_right, add_sub_cancel_right,
      map_smul, smul_eq_mul]
  refine ⟨u + p, A.vadd_mem_of_mem_direction hu.1 hpA, ?_, ?_, ?_⟩
  · intro he
    have he' : u = 0 := add_right_cancel (he.trans (zero_add p).symm)
    exact hlu.ne (by rw [he', map_zero])
  · intro t ht hmem
    exact (mul_neg_of_pos_of_neg ht hlu).ne ((hval t).symm.trans (hface ▸ hmem).2)
  · intro y hyA
    constructor
    · rintro ⟨hyP, hgy⟩
      let t := g y / g.linear u
      have ht : 0 ≤ t := div_nonneg_of_nonpos hgy hlu.le
      have htd : t * g.linear u = g y := div_mul_cancel₀ _ hlu.ne
      have hmem : y - p - t • u ∈ vectorSpan 𝕜 F := by
        rw [hker]
        refine ⟨sub_mem (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hyP hpP)
          (smul_mem _ _ hu.2), LinearMap.mem_ker.mpr ?_⟩
        rw [map_sub, hlin, map_smul, smul_eq_mul, htd, sub_self]
      have hmemA : y - p - t • u ∈ A.direction :=
        sub_mem (A.vsub_mem_direction hyA hpA) (smul_mem _ _ hu.1)
      have hz := Submodule.disjoint_def.mp hA.disjoint _ hmem hmemA
      refine ⟨t, ht, ?_⟩
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
      exact ((sub_eq_zero.mp hz).symm ▸ sub_add_cancel y p)
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, (hval t).trans_le (mul_nonpos_of_nonneg_of_nonpos ht hlu.le)⟩
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
      exact (affineSpan 𝕜 P).vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact smul_mem _ _ hu.2) hpP

end AffineMap

namespace Finset

variable {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A finite family of initially positive affine functions, with at least one
negative slope, is nonnegative up to a positive exit time and strictly positive
before that time. -/
theorem exists_pos_forall_nonneg_add_mul_iff (S : Finset ι) (b a : ι → 𝕜)
    (hb : ∀ i ∈ S, 0 < b i) (hneg : ∃ i ∈ S, a i < 0) :
    ∃ T : 𝕜, 0 < T ∧ ∀ t : 𝕜, 0 ≤ t →
      ((∀ i ∈ S, 0 ≤ b i + t * a i) ↔ t ≤ T) ∧
      ((∀ i ∈ S, 0 < b i + t * a i) ↔ t < T) := by
  classical
  let J := S.filter fun j => a j < 0
  have hJ : J.Nonempty := by
    obtain ⟨j, hj, hja⟩ := hneg
    exact ⟨j, mem_filter.mpr ⟨hj, hja⟩⟩
  obtain ⟨j, hj, hmin⟩ := J.exists_min_image (fun j => -b j / a j) hJ
  have hjS := (mem_filter.mp hj).1
  have haj : a j < 0 := (mem_filter.mp hj).2
  let T := -b j / a j
  have hT : 0 < T := div_pos_of_neg_of_neg (neg_neg_of_pos (hb j hjS)) haj
  have hzero : b j + T * a j = 0 := by
    dsimp only [T]
    field_simp [haj.ne]
    ring
  have hnonneg (t : 𝕜) (ht : 0 ≤ t) :
      (∀ i ∈ S, 0 ≤ b i + t * a i) ↔ t ≤ T := by
    constructor
    · intro htall
      have hi := htall j hjS
      nlinarith
    · intro htT i hiS
      by_cases hai : a i < 0
      · have hle : T ≤ -b i / a i := hmin i (mem_filter.mpr ⟨hiS, hai⟩)
        have hmul := (le_div_iff_of_neg hai).mp (htT.trans hle)
        linarith
      · exact add_nonneg (hb i hiS).le (mul_nonneg ht (le_of_not_gt hai))
  have hpos (t : 𝕜) (ht : 0 ≤ t) :
      (∀ i ∈ S, 0 < b i + t * a i) ↔ t < T := by
    constructor
    · intro htall
      have hi := htall j hjS
      nlinarith
    · intro htT i hiS
      by_cases hai : a i < 0
      · have hle : T ≤ -b i / a i := hmin i (mem_filter.mpr ⟨hiS, hai⟩)
        have hmul := (lt_div_iff_of_neg hai).mp (htT.trans_le hle)
        linarith
      · exact add_pos_of_pos_of_nonneg (hb i hiS) (mul_nonneg ht (le_of_not_gt hai))
  exact ⟨T, hT, fun t ht => ⟨hnonneg t ht, hpos t ht⟩⟩

end Finset
