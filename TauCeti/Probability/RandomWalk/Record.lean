/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Ladder.DepthLaw
public import TauCeti.Probability.Renewal.Measure
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Renewal.PositiveIncrements

/-!
# Descending records and ladder renewal

A descending record of a real walk is a new minimum, with ties admitted for the weak ladder.
Reversing the first `n` increments turns the record test at `n` into a half-line constraint
on the whole prefix without changing its endpoint. This relates the record measure to
occupation before killing for the reflected walk.

The successive ladder epochs enumerate these records without repetition, even on paths with
only finitely many records. When the first epoch is almost surely finite, the record depths
are the arrival times of a renewal process. In particular the record measure, which counts
time zero, is the full renewal measure of the first ladder depth.

When a strict descent occurs almost surely, allowing ties multiplies the record measure
by the reciprocal of the probability that the first weak depth is positive.

## References

* F. Caravenna and L. Chaumont, *An invariance principle for random walk bridges conditioned
  to stay positive*, arXiv:1204.6148v2, §3.2.
* P. Boutaud and P. Maillard, *A revisited proof of the Seneta-Heyde norming for branching
  random walks under optimal assumptions*, arXiv:1902.05330v3, Appendix A.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.RandomWalk

variable {weak : Bool} {k n : ℕ} {w : ℕ → ℝ}

/-- The event that time `n` is a descending record, counting ties exactly when `weak` is true. -/
def descendingRecord (weak : Bool) (n : ℕ) : Set (ℕ → ℝ) :=
  {w | ∀ j < n, position 0 n w - position 0 j w ∉ allowed weak}

@[simp]
theorem mem_descendingRecord :
    w ∈ descendingRecord weak n ↔ ∀ j < n, position 0 n w - position 0 j w ∉ allowed weak :=
  (Iff.rfl)

@[simp]
theorem descendingRecord_zero (weak : Bool) : descendingRecord weak 0 = univ := by
  ext
  simp

theorem measurableSet_descendingRecord (weak : Bool) (n : ℕ) :
    MeasurableSet (descendingRecord weak n) := by
  simp only [descendingRecord, ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    ((measurable_position_right 0 n).sub (measurable_position_right 0 j)
      (measurableSet_allowed weak)).compl

/-- Reversing the first `n` steps exchanges a record at `n` with staying in the complementary
half-line at every positive time through `n`. -/
theorem mem_descendingRecord_iff_reversePrefix :
    w ∈ descendingRecord weak n ↔
      ∀ j ∈ Icc 1 n, position 0 j (n.reversePrefix w) ∉ allowed weak := by
  rw [mem_descendingRecord]
  constructor
  · intro h j hj
    rw [position_reversePrefix 0 hj.2, zero_add]
    exact h _ (Nat.sub_lt (hj.1.trans hj.2) hj.1)
  · intro h j hj
    have := h (n - j) ⟨by omega, by omega⟩
    rwa [position_reversePrefix 0 (Nat.sub_le _ _), zero_add, Nat.sub_sub_self hj.le] at this

/-- Every finite ladder epoch is a descending record. -/
theorem mem_descendingRecord_of_ladderTime_eq (h : ladderTime weak k w = n) :
    w ∈ descendingRecord weak n := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa [eq_comm] using h
    simp
  | succ k ih =>
    obtain ⟨m, hm, -, hnm, hbetween⟩ := ladderTime_succ_eq_natCast_iff.1 h
    refine mem_descendingRecord.2 fun j hj ↦ ?_
    have hmin : position 0 m w ≤ position 0 j w := by
      rcases lt_trichotomy j m with hlt | rfl | hgt
      · exact sub_nonpos.mp (not_lt.mp fun hpos ↦
          mem_descendingRecord.1 (ih hm) j hlt (Ioi_subset_allowed weak hpos))
      · exact le_rfl
      · have := hbetween j ⟨hgt, hj⟩
        cases weak <;> simp at this <;> linarith
    cases weak <;> simp at hnm ⊢ <;> linarith

/-- The ladder epochs enumerate all descending records, including time zero. -/
theorem mem_descendingRecord_iff_exists_ladderTime :
    w ∈ descendingRecord weak n ↔ ∃ k, ladderTime weak k w = n := by
  refine ⟨fun hw ↦ ?_, fun ⟨_, h⟩ ↦ mem_descendingRecord_of_ladderTime_eq h⟩
  obtain ⟨k, hk, hk'⟩ := exists_ladderTime_le_lt_succ weak n w
  refine ⟨k, hk.eq_or_lt.resolve_right fun hlt ↦ hk'.not_ge ?_⟩
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast (ne_top_of_le_ne_top (WithTop.natCast_ne_top n) hk)
  rw [hm, Nat.cast_lt] at hlt
  exact ladderTime_succ_le_natCast_iff.2
    ⟨m, hm, n, ⟨hlt, le_rfl⟩, mem_descendingRecord.1 hw m hlt⟩

end TauCeti.Probability.RandomWalk

namespace MeasureTheory.Measure

open TauCeti.Probability.RandomWalk

variable (μ : Measure ℝ)

/-- **Record reversal.** The endpoint on a descending record has the same subprobability law
as the endpoint on paths staying in the complementary half-line. -/
theorem measure_descendingRecord_inter_preimage_position (weak : Bool) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    infinitePi (fun _ : ℕ ↦ μ) (descendingRecord weak n ∩ position 0 n ⁻¹' A) =
      infinitePi (fun _ : ℕ ↦ μ)
        {w | (∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak) ∧ position 0 n w ∈ A} := by
  have hm := (measurableSet_descendingRecord weak n).inter (measurable_position_right 0 n hA)
  rw [← (TauCeti.measurePreserving_reversePrefix μ n).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext w
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_descendingRecord_iff_reversePrefix,
    Nat.reversePrefix_reversePrefix, position_reversePrefix 0 le_rfl]
  simp

/-- The expected counting measure of descending record depths, including time zero. -/
def recordMeasure (weak : Bool) : Measure ℝ≥0 :=
  Measure.sum fun n ↦ ((infinitePi fun _ : ℕ ↦ μ).restrict (descendingRecord weak n)).map
    fun w ↦ (-position 0 n w).toNNReal

variable {μ} {weak : Bool}

theorem recordMeasure_def (weak : Bool) :
    μ.recordMeasure weak =
      Measure.sum fun n ↦ ((infinitePi fun _ : ℕ ↦ μ).restrict (descendingRecord weak n)).map
        fun w ↦ (-position 0 n w).toNNReal := (rfl)

/-- The record measure is a countable sum of finite endpoint laws. -/
instance sFinite_recordMeasure : SFinite (μ.recordMeasure weak) := by
  rw [recordMeasure_def]
  infer_instance

/-- The mass of a Borel set is the sum over times of the probabilities of records in it. -/
theorem recordMeasure_apply (weak : Bool) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    μ.recordMeasure weak A = ∑' n, infinitePi (fun _ : ℕ ↦ μ)
      {w | w ∈ descendingRecord weak n ∧ (-position 0 n w).toNNReal ∈ A} := by
  rw [recordMeasure_def, Measure.sum_apply_of_countable]
  refine tsum_congr fun n ↦ ?_
  have hm : Measurable fun w ↦ (-position 0 n w).toNNReal := by fun_prop
  rw [map_apply hm hA, restrict_apply (hm hA), inter_comm]
  rfl

/-- Split the record event according to the index of the ladder epoch. -/
private theorem measure_descendingRecord_eq_tsum (weak : Bool) (n : ℕ)
    {A : Set ℝ≥0} (hA : MeasurableSet A) :
    infinitePi (fun _ : ℕ ↦ μ) {w | w ∈ descendingRecord weak n ∧
      (-position 0 n w).toNNReal ∈ A} =
    ∑' k, infinitePi (fun _ : ℕ ↦ μ)
      {w | ladderTime weak k w = n ∧ ladderDepth weak k w ∈ A} := by
  have hset : {w | w ∈ descendingRecord weak n ∧ (-position 0 n w).toNNReal ∈ A} =
      ⋃ k, {w | ladderTime weak k w = n ∧ ladderDepth weak k w ∈ A} := by
    ext w
    simp only [mem_ofPred_eq, mem_descendingRecord_iff_exists_ladderTime, mem_iUnion]
    constructor
    · rintro ⟨⟨k, hk⟩, hA'⟩
      exact ⟨k, hk, by simpa [ladderDepth_def, hk] using hA'⟩
    · rintro ⟨k, hk, hA'⟩
      exact ⟨⟨k, hk⟩, by simpa [ladderDepth_def, hk] using hA'⟩
  rw [hset]
  apply measure_iUnion
  · exact fun i j hij ↦ disjoint_left.2 fun w hi hj ↦
      hij (eq_of_ladderTime_eq_natCast hi.1 hj.1)
  · exact fun k ↦ ((measurable_ladderTime weak k) (measurableSet_singleton (n : WithTop ℕ))).inter
      (measurable_ladderDepth weak k hA)

/-- Count records by ladder index instead of by time. The finiteness assumption ensures
that the default zero depth of an infinite epoch contributes no mass. -/
theorem recordMeasure_apply_eq_tsum
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∀ k, ladderTime weak k w ≠ ⊤)
    {A : Set ℝ≥0} (hA : MeasurableSet A) :
    μ.recordMeasure weak A =
      ∑' k, infinitePi (fun _ : ℕ ↦ μ) (ladderDepth weak k ⁻¹' A) := by
  rw [recordMeasure_apply weak hA]
  simp_rw [measure_descendingRecord_eq_tsum weak _ hA]
  rw [tsum_comm]
  refine tsum_congr fun k ↦ ?_
  exact (measure_ladderDepth_preimage_eq_tsum (hfin.mono fun w hw ↦ hw k) A).symm

variable [IsProbabilityMeasure μ]

/-- **Record renewal identity.** When the first epoch is almost surely finite, the record
measure is the renewal measure of the first depth law, including its zeroth power. -/
theorem recordMeasure_eq_renewalMeasure
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) :
    μ.recordMeasure weak = (μ.ladderDepthLaw weak).renewalMeasure := by
  ext A hA
  rw [recordMeasure_apply_eq_tsum (ae_forall_ladderTime_ne_top hfin) hA, renewalMeasure_apply]
  refine tsum_congr fun k ↦ ?_
  rw [← map_apply (measurable_ladderDepth weak k) hA, (hasLaw_ladderDepth hfin k).map_eq]

/-- **Weak and strict record measures.** When the walk eventually goes strictly below zero
almost surely, allowing ties multiplies its record measure by the reciprocal probability
of a positive first weak depth. -/
theorem recordMeasure_true_eq_inv_smul
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime false 1 w ≠ ⊤) :
    μ.recordMeasure true = (μ.ladderDepthLaw true {0}ᶜ)⁻¹ • μ.recordMeasure false := by
  have hw : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤ := by
    filter_upwards [hfin] with w hw
    refine ne_top_of_le_ne_top hw ?_
    rw [ladderTime_one, ladderTime_one]
    exact Function.hittingAfter_set_antitone _ _ (compl_subset_compl.mpr (by simp))
  have hneg := measure_Iio_pos_of_ae_ladderTime_false_one_ne_top hfin
  have h := ladderDepthLaw_singleton_zero_lt_one hneg true
  rw [recordMeasure_eq_renewalMeasure hw, recordMeasure_eq_renewalMeasure hfin,
    renewalMeasure_eq_inv_smul_cond_compl_zero h, cond_ladderDepthLaw_true_compl_zero hw h]

end MeasureTheory.Measure
