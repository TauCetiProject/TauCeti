/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Closure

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
* `Set.PairwiseDisjoint.measure_Ioo_sdiff_biUnion_Ioo_eq_zero_iff`: if the closures of the removed
  intervals are pairwise disjoint and these intervals cover almost all of an open interval
  `Ioo s t`, they cover all of `Ioo s t`. This holds for every measure that is positive on nonempty
  open sets.
* `IsClosed.exists_mem_measureReal_Ioo_inter_eq`: for every measure that vanishes on singletons, the
  real-valued measure of a nonempty closed set before one of its points takes all values from `0` to
  that of the set.
-/

public section

open Filter MeasureTheory Set Topology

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

/-- For a measure that is positive on nonempty open sets, finitely many open intervals whose
closures are pairwise disjoint cover `Ioo s t` exactly when they cover it up to a null set. -/
theorem Set.PairwiseDisjoint.measure_Ioo_sdiff_biUnion_Ioo_eq_zero_iff
    {μ : Measure unitInterval} [μ.IsOpenPosMeasure]
    {S : Finset (unitInterval × unitInterval)} {s t : unitInterval}
    (hd : (S : Set (unitInterval × unitInterval)).PairwiseDisjoint fun q ↦ Icc q.1 q.2) :
    μ (Ioo s t \ ⋃ q ∈ S, Ioo q.1 q.2) = 0 ↔ Ioo s t ⊆ ⋃ q ∈ S, Ioo q.1 q.2 := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ by simp [sdiff_eq_empty.2 h]⟩
  rw [← ae_subset] at h
  have hsub : Ioo s t ⊆ interior (⋃ q ∈ S, Icc q.1 q.2) :=
    isOpen_Ioo.subset_interior_iff.2 ((isOpen_Ioo.subset_closure_of_ae_le h).trans
      (closure_minimal (iUnion₂_mono fun _ _ ↦ Ioo_subset_Icc_self)
        (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc)))
  rw [TauCeti.interior_biUnion_of_isClosed_of_pairwiseDisjoint (fun _ _ ↦ isClosed_Icc) hd]
    at hsub
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hsub hz)
  -- As `z` is not an end of the unit interval, it is not an end of `q` either.
  have hnhds : ∀ᶠ x in 𝓝 z, x ∈ Icc q.1 q.2 := mem_interior_iff_mem_nhds.1 hzq
  have := nhdsLT_neBot_of_exists_lt ⟨s, hz.1⟩
  have := nhdsGT_neBot_of_exists_gt ⟨t, hz.2⟩
  obtain ⟨x, hxz, hx⟩ := hnhds.exists_lt
  obtain ⟨y, hzy, hy⟩ := hnhds.exists_gt
  exact mem_iUnion₂.2 ⟨q, hq, hx.1.trans_lt hxz, hzy.trans_le hy.2⟩

/-- For a measure that vanishes on singletons, every value from `0` to the real-valued measure of a
nonempty closed set `A` is attained by the part of `A` before some point of `A`. If `A` has infinite
measure, its real-valued measure is `0` by convention, and the least point of `A` has the
property. -/
theorem IsClosed.exists_mem_measureReal_Ioo_inter_eq {μ : Measure unitInterval}
    [NullSingletonClass μ] {A : Set unitInterval} (hA : IsClosed A) (hne : A.Nonempty) {u : ℝ}
    (hu : 0 ≤ u) (huA : u ≤ μ.real A) :
    ∃ t ∈ A, μ.real (Ioo 0 t ∩ A) = u := by
  by_cases hfin : μ A = ⊤
  · obtain ⟨m, hm, hmin⟩ := hA.isCompact.exists_isLeast hne
    have hm0 : Ioo 0 m ∩ A = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ (hmin hx.2).not_gt hx.1.2
    refine ⟨m, hm, ?_⟩
    rw [hm0, measureReal_empty]
    exact hu.antisymm (huA.trans_eq (by rw [measureReal_def, hfin, ENNReal.toReal_top]))
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hfin
  have hIoo (t : unitInterval) : μ.real (Ioo 0 t ∩ A) = μ.real (Ico 0 t ∩ A) :=
    measureReal_congr (Ioo_ae_eq_Ico.inter .rfl)
  have hcont : ContinuousOn (fun t ↦ μ.real (Ico 0 t ∩ A)) (Icc 0 1) := by
    have := ENNReal.continuousOn_toReal.comp (continuousOn_measure_Ico (μ := μ.restrict A)
      (a := (0 : unitInterval)) (b := 1) (measure_ne_top _ _) fun t _ ↦ measure_singleton t)
      fun t _ ↦ measure_ne_top _ _
    refine this.congr fun t _ ↦ ?_
    rw [← measureReal_restrict_apply measurableSet_Ico, Function.comp_apply, measureReal_def]
  obtain ⟨m, hm, hmax⟩ := hA.isCompact.exists_isGreatest hne
  have hfull : μ.real (Ico 0 m ∩ A) = μ.real A := by
    rw [measureReal_congr (Ico_ae_eq_Icc.inter .rfl),
      inter_eq_right.2 fun _ hx ↦ mem_Icc.2 ⟨nonneg', hmax hx⟩]
  obtain ⟨t, ht, htu⟩ := intermediate_value_Icc nonneg'
    (hcont.mono (Icc_subset_Icc_right le_one'))
    ⟨by simpa using hu, huA.trans_eq hfull.symm⟩
  -- Move `t` to the right until it meets `A`; this adds nothing to `Ico 0 t ∩ A`.
  obtain ⟨r, hr, hmin⟩ := (hA.inter isClosed_Ici).isCompact.exists_isLeast ⟨m, hm, ht.2⟩
  refine ⟨r, hr.1, (hIoo r).trans (Eq.trans ?_ htu)⟩
  congr 1
  ext x
  exact ⟨fun hx ↦ ⟨⟨hx.1.1, lt_of_not_ge fun h ↦ (hmin ⟨hx.2, h⟩).not_gt hx.1.2⟩, hx.2⟩,
    fun hx ↦ ⟨⟨hx.1.1, hx.1.2.trans_le hr.2⟩, hx.2⟩⟩
