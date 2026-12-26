/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.RandomWalk.Ladder
public import TauCeti.Probability.Renewal.Measure
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Independence.Restart
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.StoppedValue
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

A weak descent can have depth zero. The probability of such a tie is the same for a walk
and its reflection when both first weak epochs are almost surely finite. When a strict
descent occurs almost surely, conditioning on positive depth gives the strict ladder law.
The weak record measure then differs from the strict one by a constant factor.

## References

* F. Caravenna and L. Chaumont, *An invariance principle for random walk bridges conditioned
  to stay positive*, arXiv:1204.6148v2, §3.2.
* P. Boutaud and P. Maillard, *A revisited proof of the Seneta-Heyde norming for branching
  random walks under optimal assumptions*, arXiv:1902.05330v3, Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.RandomWalk

variable {weak : Bool} {k m n : ℕ} {w : ℕ → ℝ}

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

/-- At every time there is a last ladder epoch at or before it. -/
theorem exists_ladderTime_le_lt_succ (weak : Bool) (n : ℕ) (w : ℕ → ℝ) :
    ∃ k, ladderTime weak k w ≤ n ∧ n < ladderTime weak (k + 1) w := by
  induction n with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simpa using ladderTime_lt_ladderTime_succ (weak := weak) (k := 0) (w := w) (by simp)
  | succ n ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    by_cases h : ladderTime weak (k + 1) w = ⊤
    · exact ⟨k, hk.trans (Nat.cast_le.mpr n.le_succ), h ▸ WithTop.natCast_lt_top _⟩
    obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast h
    rw [hm, Nat.cast_lt] at hk'
    rcases (Nat.succ_le_of_lt hk').eq_or_lt with he | hlt
    · have heq : ladderTime weak (k + 1) w = ↑(n + 1) := by rw [hm, ← he]
      exact ⟨k + 1, heq.le, heq ▸ ladderTime_lt_ladderTime_succ h⟩
    · exact ⟨k, hk.trans (Nat.cast_le.mpr n.le_succ), by rw [hm, Nat.cast_lt]; exact hlt⟩

/-- Two ladder indices with the same finite epoch coincide. -/
theorem eq_of_ladderTime_eq_natCast (hk : ladderTime weak k w = n)
    (hm : ladderTime weak m w = n) : k = m := by
  have aux {i j : ℕ} (hi : ladderTime weak i w = n) (hj : ladderTime weak j w = n) :
      ¬ i < j := by
    intro hij
    have hlt := (ladderTime_lt_ladderTime_succ (hi ▸ WithTop.natCast_ne_top n)).trans_le
      (monotone_ladderTime weak w hij)
    exact hlt.ne (hi.trans hj.symm)
  exact le_antisymm (not_lt.mp (aux hm hk)) (not_lt.mp (aux hk hm))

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

open TauCeti.Probability TauCeti.Probability.RandomWalk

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

/-- The law of the first descending ladder depth. A failed search contributes depth zero. -/
def ladderDepthLaw (weak : Bool) : Measure ℝ≥0 :=
  (infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1)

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

theorem ladderDepthLaw_def (weak : Bool) :
    μ.ladderDepthLaw weak = (infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1) := (rfl)

theorem ladderDepthLaw_apply (weak : Bool) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    μ.ladderDepthLaw weak A = infinitePi (fun _ : ℕ ↦ μ) (ladderDepth weak 1 ⁻¹' A) := by
  rw [ladderDepthLaw_def, map_apply (measurable_ladderDepth weak 1) hA]

instance isProbabilityMeasure_ladderDepthLaw [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.ladderDepthLaw weak) := by
  rw [ladderDepthLaw_def]
  exact (isProbabilityMeasure_map_iff (measurable_ladderDepth weak 1).aemeasurable).2 inferInstance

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

/-- Disintegrate the depth event over the finite values of its ladder epoch. -/
private theorem measure_ladderDepth_preimage_eq_tsum {k : ℕ}
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak k w ≠ ⊤) (A : Set ℝ≥0) :
    infinitePi (fun _ : ℕ ↦ μ) (ladderDepth weak k ⁻¹' A) =
      ∑' n : ℕ, infinitePi (fun _ : ℕ ↦ μ)
        {w | ladderTime weak k w = n ∧ ladderDepth weak k w ∈ A} := by
  have hm : Measurable fun w ↦ (ladderTime weak k w).untop₀ := by fun_prop
  rw [← tsum_measure_inter_preimage_singleton hm]
  refine tsum_congr fun n ↦ measure_congr ?_
  filter_upwards [hfin] with w hw
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast hw
  simp [hm, and_comm]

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

/-- The depth at the `k`-th epoch has the `k`-fold convolution power of the first depth law. -/
theorem hasLaw_ladderDepth
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) (k : ℕ) :
    HasLaw (ladderDepth weak k) ((μ.ladderDepthLaw weak).convolutionPower k)
      (infinitePi fun _ : ℕ ↦ μ) := by
  let X := fun i w ↦ (ladderIncrement weak i w).2
  have hi : iIndepFun X (infinitePi fun _ : ℕ ↦ μ) :=
    (iIndepFun_ladderIncrement hfin).comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hzero : X 0 = ladderDepth weak 1 := by ext w; simp [X]
  rw [ladderDepthLaw_def, ← hzero]
  apply (hasLaw_arrival hi (fun i ↦
    (identDistrib_ladderIncrement hfin i).comp measurable_snd) k).congr
  filter_upwards [ae_forall_ladderTime_ne_top hfin] with w hw
  induction k with
  | zero => simp
  | succ k ih =>
    rw [arrival_succ, ← ih]
    exact (ladderDepth_add_snd_ladderIncrement (hw (k + 1))).symm

/-- **Record renewal identity.** When the first epoch is almost surely finite, the record
measure is the renewal measure of the first depth law, including its zeroth power. -/
theorem recordMeasure_eq_renewalMeasure
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) :
    μ.recordMeasure weak = (μ.ladderDepthLaw weak).renewalMeasure := by
  ext A hA
  rw [recordMeasure_apply_eq_tsum (ae_forall_ladderTime_ne_top hfin) hA, renewalMeasure_apply]
  refine tsum_congr fun k ↦ ?_
  rw [← map_apply (measurable_ladderDepth weak k) hA, (hasLaw_ladderDepth hfin k).map_eq]

end MeasureTheory.Measure

namespace TauCeti.Probability.RandomWalk

open Function

variable {w : ℕ → ℝ} {n : ℕ}

/-! ### The first weak descent -/

/-- The first weak descent is at `n` precisely when the walk is nonpositive there and
strictly positive at all preceding positive times. -/
theorem ladderTime_true_one_eq_natCast_iff :
    ladderTime true 1 w = n ↔ 1 ≤ n ∧ position 0 n w ≤ 0 ∧
      ∀ j ∈ Ico 1 n, 0 < position 0 j w := by
  simp [ladderTime_one, hittingAfter_eq_natCast_iff]

/-- A nonzero first weak depth is already the first strict depth. -/
theorem ladderDepth_false_one_of_ne_zero (h : ladderDepth true 1 w ≠ 0) :
    ladderDepth false 1 w = ladderDepth true 1 w := by
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast (mt ladderDepth_of_eq_top h)
  obtain ⟨hn₁, hle, hpos⟩ := ladderTime_true_one_eq_natCast_iff.1 hn
  have hlt : position 0 n w < 0 := hle.lt_of_ne fun he ↦ h (by simp [ladderDepth_def, hn, he])
  have hs : ladderTime false 1 w = n := by
    simp only [ladderTime_one, hittingAfter_eq_natCast_iff, allowed_false, mem_compl_iff,
      mem_Ici, not_le, not_lt]
    exact ⟨hn₁, hlt, fun j hj ↦ (hpos j hj).le⟩
  rw [ladderDepth_def, ladderDepth_def, hn, hs]

/-- After a first weak descent back to zero, the first strict depth is that of the walk
restarted at the tie. This includes paths that never go strictly below zero. -/
theorem ladderDepth_false_one_of_eq_zero (hn : ladderTime true 1 w = n)
    (h : ladderDepth true 1 w = 0) :
    ladderDepth false 1 w = ladderDepth false 1 ((shift ℝ)^[n] w) := by
  have hz : position 0 n w = 0 := by
    have he := coe_ladderDepth_of_eq_natCast hn
    simpa [h, eq_comm] using he
  have hp (j : ℕ) : position 0 (j + n) w = position 0 j ((shift ℝ)^[n] w) := by
    rw [add_comm, ← position_add_sub_position 0, hz, sub_zero]
  have ht : ladderTime false 1 w = ladderTime false 1 ((shift ℝ)^[n] w) + n := by
    rw [ladderTime_one, ← hittingAfter_eq_of_le_hittingAfter (Nat.le_add_left 1 n),
      add_comm n, hittingAfter_coord_add, ladderTime_one]
    · congr 2
      ext j
      rw [shift_iterate_apply, hp]
    · apply Function.le_hittingAfter
      intro j hj hj'
      rw [WithTop.coe_le_coe]
      simp only [allowed_false, mem_compl_iff, mem_Ici, not_le] at hj'
      by_contra! hle
      rcases (Nat.le_of_lt_succ hle).eq_or_lt with rfl | hlt
      · exact hj'.ne hz
      · exact hj'.not_ge ((ladderTime_true_one_eq_natCast_iff.1 hn).2.2 j ⟨hj, hlt⟩).le
  by_cases htop : ladderTime false 1 ((shift ℝ)^[n] w) = ⊤
  · rw [ladderDepth_of_eq_top htop, ladderDepth_of_eq_top (by rw [ht, htop, WithTop.top_add])]
  obtain ⟨j, hj⟩ := WithTop.exists_eq_natCast htop
  rw [hj, ← Nat.cast_add] at ht
  rw [← NNReal.coe_inj, coe_ladderDepth_of_eq_natCast ht, coe_ladderDepth_of_eq_natCast hj, hp]

/-- A first weak return to zero at time `n` is preserved by reversing and negating the
first `n` increments. The intermediate heights occur in reverse order. -/
private theorem ladderTime_true_one_eq_and_position_eq_zero_iff (n : ℕ) (w : ℕ → ℝ) :
    (ladderTime true 1 w = n ∧ position 0 n w = 0) ↔
      (ladderTime true 1 (fun i ↦ -n.reversePrefix w i) = n ∧
        position 0 n (fun i ↦ -n.reversePrefix w i) = 0) := by
  have hp (j : ℕ) (hj : j ≤ n) :
      position 0 j (fun i ↦ -n.reversePrefix w i) =
        -(position 0 n w - position 0 (n - j) w) := by
    simpa only [neg_zero, position_reversePrefix 0 hj, zero_add] using
      position_neg 0 j (n.reversePrefix w)
  by_cases hz : position 0 n w = 0
  swap
  · simp [hp n le_rfl, hz]
  simp only [ladderTime_true_one_eq_natCast_iff, hp n le_rfl, hz, tsub_self, position_zero,
    sub_zero, neg_zero, le_refl, true_and, and_true]
  refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [hp j hj.2.le, hz, zero_sub, neg_neg]
    exact h _ ⟨Nat.sub_pos_of_lt hj.2, Nat.sub_lt (hj.1.trans hj.2.le) hj.1⟩
  · have := h (n - j) ⟨Nat.sub_pos_of_lt hj.2, Nat.sub_lt (hj.1.trans hj.2.le) hj.1⟩
    rwa [hp _ (Nat.sub_le _ _), hz, zero_sub, neg_neg, Nat.sub_sub_self hj.2.le] at this

end TauCeti.Probability.RandomWalk

namespace MeasureTheory.Measure

open TauCeti.Probability TauCeti.Probability.RandomWalk

variable {μ : Measure ℝ}

/-- Split the atom at zero over the times of the first weak descent. -/
private theorem ladderDepthLaw_true_singleton_zero_eq_tsum
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤) :
    μ.ladderDepthLaw true {0} = ∑' n : ℕ, infinitePi (fun _ : ℕ ↦ μ)
      {w | ladderTime true 1 w = n ∧ position 0 n w = 0} := by
  rw [ladderDepthLaw_apply true (measurableSet_singleton _),
    measure_ladderDepth_preimage_eq_tsum hfin]
  refine tsum_congr fun n ↦ ?_
  congr 1
  ext w
  simp only [mem_ofPred_eq, mem_singleton_iff]
  exact and_congr_right fun hn ↦ by
    rw [← NNReal.coe_eq_zero, coe_ladderDepth_of_eq_natCast hn, neg_eq_zero]

/-- **Symmetry of the tie probability.** The first weak descent and ascent have the same
probability of returning to zero when both epochs are almost surely finite. -/
theorem ladderDepthLaw_true_singleton_zero_eq_neg
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤)
    (hneg : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ.neg, ladderTime true 1 w ≠ ⊤) :
    μ.ladderDepthLaw true {0} = μ.neg.ladderDepthLaw true {0} := by
  rw [ladderDepthLaw_true_singleton_zero_eq_tsum hfin,
    ladderDepthLaw_true_singleton_zero_eq_tsum hneg]
  refine tsum_congr fun n ↦ ?_
  have hr : MeasurePreserving (fun (w : ℕ → ℝ) i ↦ -w i) (infinitePi fun _ : ℕ ↦ μ)
      (infinitePi fun _ : ℕ ↦ μ.neg) :=
    ⟨by fun_prop, TauCeti.MeasureTheory.Measure.infinitePi_map_pi'
      (fun _ : ℕ ↦ μ) fun _ ↦ measurable_neg⟩
  have hm : MeasurableSet {w | ladderTime true 1 w = n ∧ position 0 n w = 0} :=
    ((measurable_ladderTime true 1) (measurableSet_singleton (n : WithTop ℕ))).inter
      (measurable_position_right 0 n (measurableSet_singleton 0))
  have hp := hr.comp (TauCeti.measurePreserving_reversePrefix μ n)
  rw [← hp.measure_preimage hm.nullMeasurableSet]
  congr 1
  exact Set.ext (ladderTime_true_one_eq_and_position_eq_zero_iff n)

variable [IsProbabilityMeasure μ]

/-- A negative first step gives a positive first depth for both ladders. -/
theorem ladderDepthLaw_singleton_zero_lt_one (h : 0 < μ (Iio 0)) (weak : Bool) :
    μ.ladderDepthLaw weak {0} < 1 := by
  rw [← tsub_pos_iff_lt, ← prob_compl_eq_one_sub (measurableSet_singleton _),
    ladderDepthLaw_apply weak (measurableSet_singleton _).compl]
  rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).measure_preimage
    measurableSet_Iio.nullMeasurableSet] at h
  refine h.trans_le (measure_mono fun w hw ↦ ?_)
  have hw' : w 0 < 0 := hw
  have ht : ladderTime weak 1 w = ↑(1 : ℕ) := by
    rw [ladderTime_one, Nat.cast_withTop]
    apply Function.hittingAfter_eq_start
    cases weak <;> simp [position_eq_add_sum, hw', hw'.le]
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, ← NNReal.coe_eq_zero,
    coe_ladderDepth_of_eq_natCast ht, position_succ, position_zero, zero_add, neg_eq_zero]
  exact hw'.ne

/-- At a tie the remaining strict depth has its original law, independently of the tie. -/
private theorem measure_tie_inter_ladderDepth_false
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤)
    {A : Set ℝ≥0} (hA : MeasurableSet A) :
    infinitePi (fun _ : ℕ ↦ μ) (ladderDepth true 1 ⁻¹' {0} ∩ ladderDepth false 1 ⁻¹' A) =
      μ.ladderDepthLaw true {0} * μ.ladderDepthLaw false A := by
  let tail := stoppedValue (fun n w ↦ (shift ℝ)^[n] w) (ladderTime true 1)
  have hτ := isStoppingTime_ladderTime true 1
  have hind := (hτ.indep_stoppedValue_shift_iterate hfin).symm.indepSet_of_measurableSet
    (measurable_measurableSpace_ladderDepth true 1 (measurableSet_singleton 0))
    (t := tail ⁻¹' (ladderDepth false 1 ⁻¹' A))
    ⟨_, measurable_ladderDepth false 1 hA, rfl⟩
  have hlaw := hτ.hasLaw_stoppedValue_shift_iterate hfin
  have htail : infinitePi (fun _ : ℕ ↦ μ) (tail ⁻¹' (ladderDepth false 1 ⁻¹' A)) =
      μ.ladderDepthLaw false A := by
    rw [ladderDepthLaw_apply false hA]
    exact hlaw.measure_eq (p := fun w ↦ ladderDepth false 1 w ∈ A)
      (measurable_ladderDepth false 1 hA)
  rw [ladderDepthLaw_apply true (measurableSet_singleton _), ← htail,
    ← hind.measure_inter_eq_mul]
  apply measure_congr
  filter_upwards [hfin] with w hw
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast hw
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, tail, stoppedValue_of_eq_natCast hn]
  exact and_congr_right fun hz ↦ by rw [ladderDepth_false_one_of_eq_zero hn hz]

/-- The positive part of the first weak depth law is the strict law weighted by the
probability of a nonzero first weak depth. -/
theorem restrict_ladderDepthLaw_true_compl_zero
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤) :
    (μ.ladderDepthLaw true).restrict {0}ᶜ =
      μ.ladderDepthLaw true {0}ᶜ • μ.ladderDepthLaw false := by
  ext A hA
  rw [restrict_apply hA, smul_apply, smul_eq_mul]
  apply (ENNReal.add_right_inj
    (ENNReal.mul_ne_top (measure_ne_top (μ.ladderDepthLaw true) {0})
      (measure_ne_top (μ.ladderDepthLaw false) A))).mp
  rw [← add_mul, prob_add_prob_compl (measurableSet_singleton _), one_mul,
    ← measure_tie_inter_ladderDepth_false hfin hA, inter_comm,
    ladderDepthLaw_apply false hA, ladderDepthLaw_apply true
      (hA.inter (measurableSet_singleton 0).compl)]
  refine Eq.trans (congrArg (_ + ·) ?_) (measure_inter_add_sdiff _
    (measurable_ladderDepth true 1 (measurableSet_singleton 0)))
  congr 1
  ext w
  simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_sdiff]
  exact and_congr_left fun hz ↦ by rw [ladderDepth_false_one_of_ne_zero hz]

/-- The weak ladder law is a mixture of the point mass at zero and the strict ladder law. -/
theorem ladderDepthLaw_true_eq_add
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤) :
    μ.ladderDepthLaw true = μ.ladderDepthLaw true {0} • dirac 0 +
      μ.ladderDepthLaw true {0}ᶜ • μ.ladderDepthLaw false := by
  rw [← restrict_singleton, ← restrict_ladderDepthLaw_true_compl_zero hfin,
    restrict_add_restrict_compl (measurableSet_singleton _)]

/-- Conditioning the first weak depth to be nonzero gives the strict ladder law. -/
theorem cond_ladderDepthLaw_true_compl_zero
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤)
    (h : μ.ladderDepthLaw true {0} < 1) :
    (μ.ladderDepthLaw true)[|{0}ᶜ] = μ.ladderDepthLaw false := by
  have hq : μ.ladderDepthLaw true {0}ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
    exact (tsub_pos_of_lt h).ne'
  rw [ProbabilityTheory.cond, restrict_ladderDepthLaw_true_compl_zero hfin, smul_smul,
    ENNReal.inv_mul_cancel hq (measure_ne_top _ _), one_smul]

/-- If a strict descent occurs almost surely, the increment law charges the negative half-line. -/
theorem measure_Iio_pos_of_ae_ladderTime_false_one_ne_top
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime false 1 w ≠ ⊤) :
    0 < μ (Iio 0) := by
  by_contra! h
  have ha : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∀ i, 0 ≤ w i := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hi := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).quasiMeasurePreserving
    exact hi.ae ((measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h)).mono
      fun x hx ↦ not_lt.mp hx)
  obtain ⟨w, hf, ha'⟩ := (hfin.and ha).exists
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast hf
  have hs : w ∈ survives false 0 n := by
    refine mem_survives.2 fun j _ ↦ ?_
    simp only [allowed_false, mem_Ici, position_eq_add_sum, zero_add]
    exact Finset.sum_nonneg fun i _ ↦ ha' i
  exact (natCast_lt_ladderTime_one_iff.2 hs).ne hn.symm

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
