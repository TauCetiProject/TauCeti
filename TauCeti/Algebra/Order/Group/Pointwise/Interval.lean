/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.NoncommRing

/-!
# Pointwise sums, iterated sumsets, reciprocals and affine reparametrizations of intervals

`Set.Icc_mul_Icc_of_semilatticeSup` and `Set.Icc_add_Icc_of_semilatticeSup` identify the
pointwise product and sum of two nonempty closed intervals with the interval obtained by
combining their endpoints.

`Set.nsmul_Icc_subset` bounds the `k`-fold sumset of `[a, b]` by `[k • a, k • b]`,
using only a preorder and monotonicity of addition on both sides.

In an ordered field, for `a < b` the affine reparametrization `s ↦ a + s (b - a)` maps `(0, 1)`
bijectively onto `(a, b)` (`Set.bijOn_add_mul_sub_Ioo`); it reindexes sums over the times of a
path on `[0, 1]` by the parameters of a segment.
`Set.Icc_subset_preimage_affine_iff` transports containment of a closed interval under a positive
affine map to containment of the interval between the transformed endpoints.

In a linearly ordered division ring, the reciprocals of a closed interval with positive endpoints
form the closed interval between the reciprocals of its endpoints, in reverse order
(`Set.image_inv_Icc_of_pos`), and the reciprocals of an unordered closed interval not containing
`0` form the unordered closed interval between the reciprocals of its endpoints
(`Set.image_inv_uIcc_of_notMem`). Mathlib's `Set.image_inv_Icc` is the ordered-group version.
For `c < 1` the fractional linear map `v ↦ v / (1 - c + c v)`, which fixes `0` and `1`, maps
`(0, 1)` bijectively onto itself (`Set.bijOn_div_one_sub_add_mul_Ioo`).

For real `a < b`, the normalization `t ↦ (t - a) / (b - a)` maps `[a, b]` into, onto and
monotonically to `[0, 1]` (`TauCeti.mapsTo_sub_div_sub_Icc`,
`TauCeti.monotoneOn_sub_div_sub_Icc` and `TauCeti.image_sub_div_sub_Icc`), matching the
normalized-position theorem `TauCeti.sub_div_sub_mem_Icc`.
-/

public section

open scoped Pointwise Interval

namespace Set

/-- A closed interval lies in the preimage under a positive affine map exactly when the
interval between the transformed endpoints lies in the target set. -/
theorem Icc_subset_preimage_affine_iff {K : Type*} [DivisionSemiring K] [PartialOrder K]
    [PosMulReflectLT K] [IsOrderedCancelAddMonoid K] [ExistsAddOfLE K]
    {a : K} (ha : 0 < a) (b c d : K) (s : Set K) :
    Icc c d ⊆ (a * · + b) ⁻¹' s ↔ Icc (a * c + b) (a * d + b) ⊆ s := by
  rw [← image_subset_iff, image_affine_Icc ha]

/-- The `k`-fold sumset of a closed interval lies between the corresponding multiples of its
endpoints. -/
theorem nsmul_Icc_subset {A : Type*} [AddMonoid A] [Preorder A] [AddLeftMono A]
    [AddRightMono A] (a b : A) (k : ℕ) : k • Icc a b ⊆ Icc (k • a) (k • b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [succ_nsmul]
    exact (add_subset_add ih Subset.rfl).trans (Icc_add_Icc_subset _ _ _ _)

/-- In a linearly ordered division ring, the reciprocals of a closed interval with positive
endpoints form the closed interval between the reciprocals of its endpoints, in reverse order. -/
theorem image_inv_Icc_of_pos {K : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : K} (ha : 0 < a) (hb : 0 < b) :
    Inv.inv '' Icc a b = Icc b⁻¹ a⁻¹ := by
  -- Both `x⁻¹ ∈ [a, b]` and `x ∈ [b⁻¹, a⁻¹]` force `0 < x`, where inversion reverses the order.
  rw [inv_involutive.image_eq_preimage_symm]
  ext x
  rcases lt_or_ge 0 x with hx | hx
  · simp only [mem_preimage, mem_Icc, le_inv_comm₀ ha hx, inv_le_comm₀ hx hb, and_comm]
  · exact iff_of_false (fun hx' ↦ ((inv_nonpos.2 hx).trans_lt ha).not_ge hx'.1)
      fun hx' ↦ ((inv_pos.2 hb).trans_le hx'.1).not_ge hx

/-- In a linearly ordered division ring, the reciprocals of an unordered closed interval not
containing `0` form the unordered closed interval between the reciprocals of its endpoints. -/
theorem image_inv_uIcc_of_notMem {K : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : K} (h : (0 : K) ∉ [[a, b]]) :
    Inv.inv '' [[a, b]] = [[a⁻¹, b⁻¹]] := by
  wlog hab : a ≤ b generalizing a b
  · rw [uIcc_comm, this (uIcc_comm a b ▸ h) (le_of_not_ge hab), uIcc_comm]
  rw [uIcc_of_le hab] at h ⊢
  rcases lt_or_ge 0 a with ha | ha
  · rw [image_inv_Icc_of_pos ha (ha.trans_le hab), uIcc_of_ge (inv_anti₀ ha hab)]
  -- The negative case reflects through `0` to the positive one: inversion commutes with
  -- negation, `(-x)⁻¹ = -x⁻¹`.
  have hb : b < 0 := lt_of_not_ge fun hb ↦ h ⟨ha, hb⟩
  have hS : Icc a b = Neg.neg '' Icc (-b) (-a) := by rw [image_neg_Icc, neg_neg, neg_neg]
  rw [hS, image_comm fun x ↦ inv_neg (a := x),
    image_inv_Icc_of_pos (neg_pos.2 hb) (neg_pos.2 (hab.trans_lt hb)),
    ← uIcc_of_le (inv_anti₀ (neg_pos.2 hb) (neg_le_neg hab)), image_neg_uIcc]
  simp only [inv_neg, neg_neg]

/-- For `a < b`, the affine reparametrization `s ↦ a + s (b - a)` maps `(0, 1)` bijectively onto
`(a, b)`. -/
theorem bijOn_add_mul_sub_Ioo {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (hab : a < b) : BijOn (fun s : K ↦ a + s * (b - a)) (Ioo 0 1) (Ioo a b) := by
  have hd : 0 < b - a := sub_pos.2 hab
  have hf : (fun s : K ↦ a + s * (b - a)) = ((b - a) * · + a) :=
    funext fun s ↦ by rw [add_comm, mul_comm]
  have h := (((add_left_injective a).comp (mul_right_injective₀ hd.ne')).injOn
    (s := Ioo (0 : K) 1)).bijOn_image
  rw [hf]
  rwa [Function.comp_def, image_affine_Ioo hd, mul_zero, zero_add, mul_one, sub_add_cancel] at h

/-- For `c < 1`, the fractional linear map `v ↦ v / (1 - c + c v)` maps `(0, 1)` bijectively onto
itself. -/
theorem bijOn_div_one_sub_add_mul_Ioo {K : Type*} [DivisionRing K] [PartialOrder K]
    [IsStrictOrderedRing K] [PosMulReflectLT K] {c : K} (hc : c < 1) :
    BijOn (fun v : K ↦ v / (1 - c + c * v)) (Ioo 0 1) (Ioo 0 1) := by
  have := MulPosReflectLE.of_posMulReflectLT_of_mulPosMono K
  have hc' : 0 < 1 - c := sub_pos.2 hc
  have hD {v : K} (hv : v ∈ Ioo (0 : K) 1) : v < 1 - c + c * v := by
    rw [← sub_pos, show 1 - c + c * v - v = (1 - c) * (1 - v) by noncomm_ring]
    exact mul_pos hc' (sub_pos.2 hv.2)
  have hE {u : K} (hu : u ∈ Ioo (0 : K) 1) : u * (1 - c) < 1 - u * c := by
    rw [mul_one_sub]
    exact sub_lt_sub_right hu.2 _
  have hE' {u : K} (hu : u ∈ Ioo (0 : K) 1) : 0 < 1 - u * c := (mul_pos hu.1 hc').trans (hE hu)
  -- The inverse is `u ↦ (1 - u c)⁻¹ u (1 - c)`.
  have hmaps {v : K} (hv : v ∈ Ioo (0 : K) 1) : v / (1 - c + c * v) ∈ Ioo (0 : K) 1 :=
    ⟨div_pos hv.1 (hv.1.trans (hD hv)), (div_lt_one₀ (hv.1.trans (hD hv))).2 (hD hv)⟩
  have hmaps' {u : K} (hu : u ∈ Ioo (0 : K) 1) :
      (1 - u * c)⁻¹ * (u * (1 - c)) ∈ Ioo (0 : K) 1 :=
    ⟨mul_pos (inv_pos.2 (hE' hu)) (mul_pos hu.1 hc'), (inv_mul_lt_one₀ (hE' hu)).2 (hE hu)⟩
  refine InvOn.bijOn (f' := fun u ↦ (1 - u * c)⁻¹ * (u * (1 - c)))
    ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩ (fun v hv ↦ hmaps hv) (fun u hu ↦ hmaps' hu)
  · have h := div_mul_cancel₀ v (hv.1.trans (hD hv)).ne'
    dsimp only
    rw [inv_mul_eq_iff_eq_mul₀ (hE' (hmaps hv)).ne', sub_mul, one_mul, mul_assoc,
      eq_sub_iff_add_eq, ← mul_add, h]
  · have hv := hmaps' hu
    dsimp only
    rw [div_eq_iff (hv.1.trans (hD hv)).ne', mul_add, ← mul_assoc u c, ← sub_eq_iff_eq_add,
      ← one_sub_mul, mul_inv_cancel_left₀ (hE' hu).ne']

/-- In a cancellative ordered commutative monoid with suprema and quotients of
comparable elements, the pointwise product of two nonempty closed intervals is the
closed interval with the products of the corresponding endpoints. -/
@[to_additive /-- In a cancellative ordered additive commutative monoid with suprema and
differences of comparable elements, the pointwise sum of two nonempty closed intervals
is the closed interval with the sums of the corresponding endpoints. -/]
theorem Icc_mul_Icc_of_semilatticeSup {α : Type*} [CommMonoid α] [SemilatticeSup α]
    [IsOrderedCancelMonoid α] [ExistsMulOfLE α] {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b * Icc c d = Icc (a * c) (b * d) := by
  refine (Icc_mul_Icc_subset _ _ _ _).antisymm ?_
  intro z ⟨hz₁, hz₂⟩
  obtain ⟨u, hu, rfl⟩ := exists_one_le_mul_of_le hab
  obtain ⟨v, hv, rfl⟩ := exists_one_le_mul_of_le hcd
  obtain ⟨t, ht₀, rfl⟩ := exists_one_le_mul_of_le hz₁
  have ht : t ≤ u * v := (mul_le_mul_iff_left (a * c)).mp (calc
    (a * c) * t ≤ (a * u) * (c * v) := hz₂
    _ = (a * c) * (u * v) := by ac_rfl)
  -- Assign the excess of `t ⊔ u` over `u` to the second interval.
  obtain ⟨q, hq₀, hq⟩ := exists_one_le_mul_of_le (le_sup_right : u ≤ t ⊔ u)
  have hqv : q ≤ v :=
    (mul_le_mul_iff_left u).mp (hq ▸ sup_le ht (le_mul_of_one_le_right' hv))
  have hqt : q ≤ t := (mul_le_mul_iff_left u).mp
    (hq ▸ sup_le (le_mul_of_one_le_left' hu) (le_mul_of_one_le_right' ht₀))
  obtain ⟨r, hr₀, hr⟩ := exists_one_le_mul_of_le hqt
  have hru : r ≤ u := (mul_le_mul_iff_left q).mp (calc
    q * r = t := hr
    _ ≤ t ⊔ u := le_sup_left
    _ = q * u := hq.symm.trans (mul_comm u q))
  exact Set.mem_mul.mpr
    ⟨a * r, ⟨le_mul_of_one_le_right' hr₀, mul_le_mul_right hru _⟩,
      c * q, ⟨le_mul_of_one_le_right' hq₀, mul_le_mul_right hqv _⟩, by
        rw [← hr]
        ac_rfl⟩

end Set

namespace TauCeti

open Set

/-- The normalization `t ↦ (t - a) / (b - a)` maps `[a, b]` into `[0, 1]` when `a < b`. -/
theorem mapsTo_sub_div_sub_Icc (a b : ℝ) (hab : a < b) :
    MapsTo (fun t : ℝ ↦ (t - a) / (b - a)) (Icc a b) (Icc (0 : ℝ) 1) := by
  intro t ht
  simpa using (iccHomeoI a b hab ⟨t, ht⟩).property

/-- The normalization `t ↦ (t - a) / (b - a)` is monotone on `[a, b]` when `a < b`. -/
theorem monotoneOn_sub_div_sub_Icc (a b : ℝ) (hab : a < b) :
    MonotoneOn (fun t : ℝ ↦ (t - a) / (b - a)) (Icc a b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  intro s _ t _ hst
  exact div_le_div_of_nonneg_right (sub_le_sub_right hst a) hba.le

/-- The normalization `t ↦ (t - a) / (b - a)` maps `[a, b]` onto `[0, 1]` when `a < b`. -/
theorem image_sub_div_sub_Icc (a b : ℝ) (hab : a < b) :
    (fun t : ℝ ↦ (t - a) / (b - a)) '' Icc a b = Icc (0 : ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mapsTo_sub_div_sub_Icc a b hab ht
  · intro hu
    let x : Icc a b := (iccHomeoI a b hab).symm ⟨u, hu⟩
    have hxval : (x : ℝ) = (b - a) * u + a := by
      rw [show x = (iccHomeoI a b hab).symm ⟨u, hu⟩ from rfl, iccHomeoI_symm_apply_coe]
    refine ⟨(x : ℝ), x.property, ?_⟩
    rw [hxval]
    field_simp [(sub_pos.2 hab).ne']
    ring

end TauCeti
