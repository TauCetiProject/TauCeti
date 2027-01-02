/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Lengths of complements of open intervals in the unit interval

This file computes the length of what is left of the unit interval, or of a subinterval, when
finitely many pairwise disjoint open intervals are removed. It is used for paths that are cut open
at finitely many places, where the length left before a point is the new parameter of that point.

## Main declarations

* `unitInterval.volume_real_Ioo_sdiff_biUnion_Ioo` and `unitInterval.volume_real_compl_biUnion_Ioo`:
  the length that is left.
* `Set.PairwiseDisjoint.exists_nat_sub_eq_volume_real_Ioo_sdiff_biUnion_Ioo_add`: if the lengths of
  the removed intervals are multiples of `p`, so is the length that is lost.
-/

public section

open MeasureTheory Set

namespace unitInterval

/-- The length of an open interval of the unit interval. -/
theorem volume_real_Ioo_of_le {s t : unitInterval} (hst : s ≤ t) :
    volume.real (Ioo s t) = (t : ℝ) - s := by
  rw [measureReal_def, volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hst)]

section Finset

variable {S : Finset (unitInterval × unitInterval)} {s t : unitInterval}

/-- Remove finitely many pairwise disjoint open intervals from `Ioo s t`, where `s` and `t` lie in
none of them. What is left has the length of `Ioo s t` minus the lengths of the intervals between
`s` and `t`. -/
theorem volume_real_Ioo_sdiff_biUnion_Ioo (hle : ∀ q ∈ S, q.1 ≤ q.2)
    (hd : (S : Set (unitInterval × unitInterval)).PairwiseDisjoint fun q ↦ Ioo q.1 q.2)
    (hst : s ≤ t) (hs : s ∉ ⋃ q ∈ S, Ioo q.1 q.2) (ht : t ∉ ⋃ q ∈ S, Ioo q.1 q.2) :
    volume.real (Ioo s t \ ⋃ q ∈ S, Ioo q.1 q.2) =
      t - s - ∑ q ∈ S with s ≤ q.1 ∧ q.2 ≤ t, ((q.2 : ℝ) - q.1) := by
  simp only [mem_iUnion₂, not_exists] at hs ht
  have hU : Ioo s t ∩ ⋃ q ∈ S, Ioo q.1 q.2 =
      ⋃ q ∈ S.filter fun q ↦ s ≤ q.1 ∧ q.2 ≤ t, Ioo q.1 q.2 := by
    ext x
    simp only [mem_inter_iff, mem_iUnion₂, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hx, q, hq, hxq⟩
      exact ⟨q, ⟨hq, le_of_not_gt fun h ↦ hs q hq ⟨h, hx.1.trans hxq.2⟩,
        le_of_not_gt fun h ↦ ht q hq ⟨hxq.1.trans hx.2, h⟩⟩, hxq⟩
    · rintro ⟨q, ⟨hq, hsq, hqt⟩, hxq⟩
      exact ⟨⟨hsq.trans_lt hxq.1, hxq.2.trans_le hqt⟩, q, hq, hxq⟩
  have hsum := measureReal_biUnion_finset (μ := volume)
    (hd.subset (Finset.coe_subset.2 (S.filter_subset fun q ↦ s ≤ q.1 ∧ q.2 ≤ t)))
    fun _ _ ↦ measurableSet_Ioo
  rw [Finset.sum_congr rfl fun q hq ↦ volume_real_Ioo_of_le (hle q (Finset.mem_filter.1 hq).1),
    ← hU] at hsum
  have := measureReal_inter_add_sdiff (μ := volume) (s := Ioo s t)
    (S.measurableSet_biUnion fun q _ ↦ measurableSet_Ioo (a := q.1) (b := q.2))
  rw [volume_real_Ioo_of_le hst] at this
  linarith

/-- The complement of finitely many pairwise disjoint open intervals has length `1` minus the sum of
their lengths. -/
theorem volume_real_compl_biUnion_Ioo (hle : ∀ q ∈ S, q.1 ≤ q.2)
    (hd : (S : Set (unitInterval × unitInterval)).PairwiseDisjoint fun q ↦ Ioo q.1 q.2) :
    volume.real (⋃ q ∈ S, Ioo q.1 q.2)ᶜ = 1 - ∑ q ∈ S, ((q.2 : ℝ) - q.1) := by
  rw [probReal_compl_eq_one_sub (S.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo),
    measureReal_biUnion_finset hd fun _ _ ↦ measurableSet_Ioo,
    Finset.sum_congr rfl fun q hq ↦ volume_real_Ioo_of_le (hle q hq)]

end Finset

end unitInterval

open unitInterval

/-- Remove finitely many pairwise disjoint open intervals, whose lengths are natural multiples of
`p`, from `Ioo s t`, where `s` and `t` lie in none of them. What is left has the length of `Ioo s t`
up to a natural multiple of `p`. -/
theorem Set.PairwiseDisjoint.exists_nat_sub_eq_volume_real_Ioo_sdiff_biUnion_Ioo_add
    {S : Finset (unitInterval × unitInterval)} {s t : unitInterval} {p : ℝ}
    (hd : (S : Set (unitInterval × unitInterval)).PairwiseDisjoint fun q ↦ Ioo q.1 q.2)
    (hlen : ∀ q ∈ S, ∃ n : ℕ, (q.2 : ℝ) - q.1 = n * p) (hst : s ≤ t)
    (hs : s ∉ ⋃ q ∈ S, Ioo q.1 q.2) (ht : t ∉ ⋃ q ∈ S, Ioo q.1 q.2) :
    ∃ n : ℕ, (t : ℝ) - s = volume.real (Ioo s t \ ⋃ q ∈ S, Ioo q.1 q.2) + n * p := by
  rcases lt_or_ge p 0 with hp | hp
  · -- All intervals of the family are empty.
    have hU : ⋃ q ∈ S, Ioo q.1 q.2 = ∅ := by
      refine iUnion_eq_empty.2 fun q ↦ iUnion_eq_empty.2 fun hq ↦ ?_
      obtain ⟨n, hn⟩ := hlen q hq
      exact Ioo_eq_empty_of_le (Subtype.coe_le_coe.1
        (sub_nonpos.1 (hn.trans_le (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hp.le))))
    exact ⟨0, by rw [hU, sdiff_empty, volume_real_Ioo_of_le hst, Nat.cast_zero, zero_mul, add_zero]⟩
  have hle (q) (hq : q ∈ S) : q.1 ≤ q.2 := by
    obtain ⟨n, hn⟩ := hlen q hq
    exact Subtype.coe_le_coe.1 (sub_nonneg.1 ((by positivity : 0 ≤ n * p).trans_eq hn.symm))
  have hsum : ∑ q ∈ S with s ≤ q.1 ∧ q.2 ≤ t, ((q.2 : ℝ) - q.1) ∈ AddSubmonoid.multiples p :=
    sum_mem fun q hq ↦ by
      obtain ⟨n, hn⟩ := hlen q (Finset.mem_filter.1 hq).1
      exact (AddSubmonoid.mem_multiples_iff _ _).2 ⟨n, by rw [hn, nsmul_eq_mul]⟩
  obtain ⟨n, hn⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 hsum
  refine ⟨n, ?_⟩
  rw [volume_real_Ioo_sdiff_biUnion_Ioo hle hd hst hs ht, ← hn, nsmul_eq_mul, sub_add_cancel]
