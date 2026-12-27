/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Lengths of complements of open intervals in the unit interval

This file computes the length of what is left of the unit interval, or of a subinterval, when
finitely many pairwise disjoint open intervals are removed. It is used for paths that are cut open
at finitely many places, where the length left before a point is the new parameter of that point.

## Main declarations

* `unitInterval.volume_real_Ioo_sdiff_biUnion_Ioo` and `unitInterval.volume_real_compl_biUnion_Ioo`:
  the length that is left.
* `unitInterval.volume_real_Ioo_sdiff_biUnion_Ioo_eq_zero_iff`: if the closures of the removed
  intervals are pairwise disjoint and nothing is left up to a null set, nothing is left.
* `unitInterval.exists_mem_volume_real_Ioo_inter_eq`: the length of a closed set before one of its
  points takes all intermediate values.
-/

public section

open Filter MeasureTheory Set Topology

namespace unitInterval

/-- The length of an open interval of the unit interval. -/
theorem volume_real_Ioo_of_le {s t : unitInterval} (hst : s ≤ t) :
    volume.real (Ioo s t) = (t : ℝ) - s := by
  rw [measureReal_def, volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hst)]

private theorem Ioo_zero_ae_eq_Iio (t : unitInterval) :
    (Ioo 0 t : Set unitInterval) =ᵐ[volume] Iio t := by
  rw [← Ico_bot]
  exact Ioo_ae_eq_Ico

private theorem Ioo_zero_one_ae_eq_univ :
    (Ioo 0 1 : Set unitInterval) =ᵐ[volume] univ := by
  simpa only [univ_eq_Icc] using Ioo_ae_eq_Icc (a := (0 : unitInterval)) (b := 1)

/-- Every length up to that of a closed set `A` containing `1` is attained by the part of `A` before
some point of `A`. -/
theorem exists_mem_volume_real_Ioo_inter_eq {A : Set unitInterval} (hA : IsClosed A)
    (h1 : 1 ∈ A) {u : ℝ} (hu : 0 ≤ u) (huA : u ≤ volume.real A) :
    ∃ t ∈ A, volume.real (Ioo 0 t ∩ A) = u := by
  have hlip : LipschitzWith 1 fun t : unitInterval ↦ volume.real (A ∩ Iio t) := by
    refine LipschitzWith.of_le_add fun s t ↦ ?_
    calc volume.real (A ∩ Iio s) ≤ volume.real (A ∩ Iio t ∪ Ico t s) :=
          measureReal_mono fun x hx ↦ (lt_or_ge x t).imp (⟨hx.1, ·⟩) (⟨·, hx.2⟩)
      _ ≤ volume.real (A ∩ Iio t) + volume.real (Ico t s) := measureReal_union_le _ _
      _ ≤ volume.real (A ∩ Iio t) + dist s t := by
          gcongr
          rw [measureReal_def, volume_Ico, ENNReal.toReal_ofReal', Subtype.dist_eq, Real.dist_eq]
          exact max_le (le_abs_self _) (abs_nonneg _)
  have hfull : volume.real (A ∩ Iio 1) = volume.real A := by
    simpa using measureReal_congr (EventuallyEqSet.rfl.inter
      ((Ioo_zero_ae_eq_Iio 1).symm.trans Ioo_zero_one_ae_eq_univ))
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hlip.continuous
    ⟨0, by simpa [show Iio (0 : unitInterval) = ∅ from Iio_bot] using hu⟩
    ⟨1, by simpa only [hfull] using huA⟩
  -- Move `t` to the right until it meets `A`; this adds nothing to `A ∩ Iio t`.
  obtain ⟨r, hr, hmin⟩ := (hA.inter isClosed_Ici).isCompact.exists_isLeast ⟨1, h1, le_one' (t := t)⟩
  refine ⟨r, hr.1, (measureReal_congr ((Ioo_zero_ae_eq_Iio r).inter .rfl)).trans
    (Eq.trans ?_ ht)⟩
  congr 1
  ext x
  exact ⟨fun hx ↦ ⟨hx.2, lt_of_not_ge fun h ↦ (hmin ⟨hx.2, h⟩).not_gt hx.1⟩,
    fun hx ↦ ⟨lt_of_lt_of_le hx.2 hr.2, hx.1⟩⟩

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
  have h := volume_real_Ioo_sdiff_biUnion_Ioo hle hd
    (zero_le_one' unitInterval) (by simp) (by simp [not_lt_of_ge le_one'])
  rw [Set.sdiff_eq, measureReal_congr (Ioo_zero_one_ae_eq_univ.inter .rfl), univ_inter] at h
  rwa [Finset.filter_true_of_mem fun q _ ↦ ⟨nonneg', le_one'⟩, Icc.coe_one, Icc.coe_zero,
    sub_zero] at h

/-- Finitely many open intervals whose closures are pairwise disjoint cover `Ioo s t` exactly when
they cover it up to a null set. -/
theorem volume_real_Ioo_sdiff_biUnion_Ioo_eq_zero_iff
    (hd : (S : Set (unitInterval × unitInterval)).PairwiseDisjoint fun q ↦ Icc q.1 q.2) :
    volume.real (Ioo s t \ ⋃ q ∈ S, Ioo q.1 q.2) = 0 ↔ Ioo s t ⊆ ⋃ q ∈ S, Ioo q.1 q.2 := by
  refine ⟨fun h z hz ↦ by_contra fun hzS ↦ ?_, fun h ↦ by simp [sdiff_eq_empty.2 h]⟩
  rw [measureReal_eq_zero_iff] at h
  have hnull {a b : unitInterval} (hab : a < b) (hsub : Ioo a b ⊆ Ioo s t) :
      ¬ Ioo a b ⊆ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ := fun h' ↦ by
    have := measure_mono_null (subset_inter hsub h') h
    rw [volume_Ioo, ENNReal.ofReal_eq_zero] at this
    exact this.not_gt (sub_pos.2 hab)
  -- Intervals of the family accumulate at `z` from both sides.
  have hr : ∃ᶠ x in 𝓝[>] z, ∃ q ∈ S, x ∈ Ioo q.1 q.2 := fun h' ↦ by
    obtain ⟨w, hw, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hz.2).1 h'
    exact hnull hw.1 (Ioo_subset_Ioo hz.1.le hw.2) fun x hx ↦ by simpa using hsub hx
  have hl : ∃ᶠ x in 𝓝[<] z, ∃ q ∈ S, x ∈ Ioo q.1 q.2 := fun h' ↦ by
    obtain ⟨w, hw, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hz.1).1 h'
    exact hnull hw.2 (Ioo_subset_Ioo hw.1 hz.2.le) fun x hx ↦ by simpa using hsub hx
  obtain ⟨q, hq, hzq⟩ := (S.frequently_exists).1 hr
  obtain ⟨r, hrS, hzr⟩ := (S.frequently_exists).1 hl
  have hmem {q : unitInterval × unitInterval} {l : Filter unitInterval} (hl : l ≤ 𝓝 z)
      (h : ∃ᶠ x in l, x ∈ Ioo q.1 q.2) : z ∈ Icc q.1 q.2 :=
    isClosed_Icc.mem_of_frequently_of_tendsto (h.mono fun _ ↦ (Ioo_subset_Icc_self ·)) hl
  have hzq' := hmem nhdsWithin_le_nhds hzq
  obtain rfl : q = r := hd.elim_set hq hrS z hzq' (hmem nhdsWithin_le_nhds hzr)
  obtain ⟨x, hx, hzx⟩ := (hzq.and_eventually self_mem_nhdsWithin).exists
  obtain ⟨y, hy, hyz⟩ := (hzr.and_eventually self_mem_nhdsWithin).exists
  exact hzS (mem_iUnion₂.2 ⟨q, hq, hy.1.trans hyz, lt_trans hzx hx.2⟩)

end Finset

end unitInterval
