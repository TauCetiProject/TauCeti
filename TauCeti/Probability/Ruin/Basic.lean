/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Basic.ENNReal.Real

/-!
# Ruin of an embedded random walk

For real increments `Y i`, the walk at time `n` is `∑ i ∈ Finset.range n, Y i`.
Ruin from capital `u` means that this sum strictly exceeds `u` at some time, including time
zero. We define its probability `ruinProb` and its first occurrence `ruinTime`, using Mathlib's
extended hitting time. In particular the time is `⊤` when ruin never occurs.

The ruin probability is nonincreasing in the capital and is the strict tail of the supremum
of the walk. The time of ruin is a stopping time for the natural filtration of the partial
sums. These interfaces allow both asymptotic arguments about the supremum and optional stopping
arguments about the overshoot. Neither definition requires independence or measurability;
measurability is assumed only for the measurable-event and stopping-time results.

For the zero walk, ruin never occurs at nonnegative capital. Negative initial capital gives
ruin at time zero for every walk.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, §11.1, pp. 71–72: ruin of the embedded walk and its supremum.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} (Y : ℕ → Ω → ℝ) (u : ℝ)

/-- The first time the partial sums of `Y` strictly exceed the initial capital `u`, or `⊤`
if this never happens. The walk starts at zero, so negative capital gives ruin at time zero. -/
def ruinTime : Ω → WithTop ℕ :=
  hittingAfter (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (Ioi u) 0

lemma ruinTime_def : ruinTime Y u =
    hittingAfter (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (Ioi u) 0 := (rfl)

variable {Y u} {ω : Ω} {n : ℕ}

/-- Ruin never occurs exactly when every partial sum is at most the initial capital. -/
@[simp]
theorem ruinTime_eq_top_iff : ruinTime Y u ω = ⊤ ↔
    ∀ n, ∑ i ∈ Finset.range n, Y i ω ≤ u := by
  simp [ruinTime_def, hittingAfter_eq_top_iff]

/-- The time of ruin is finite exactly on the strict ruin event. -/
theorem ruinTime_ne_top_iff : ruinTime Y u ω ≠ ⊤ ↔
    ∃ n, u < ∑ i ∈ Finset.range n, Y i ω := by
  simp [ruinTime_eq_top_iff]

/-- Ruin has occurred by time `n` exactly when one of the first `n + 1` partial sums exceeds
the capital. -/
theorem ruinTime_le_iff : ruinTime Y u ω ≤ n ↔
    ∃ k ≤ n, u < ∑ i ∈ Finset.range k, Y i ω := by
  simpa [ruinTime_def] using (hittingAfter_le_iff (u := fun n ω ↦
    ∑ i ∈ Finset.range n, Y i ω) (s := Ioi u) (n := 0) (i := n) (ω := ω))

/-- Ruin occurs at time zero exactly when the initial capital is negative. -/
@[simp]
theorem ruinTime_eq_zero_iff : ruinTime Y u ω = 0 ↔ u < 0 := by
  simpa using (ruinTime_le_iff (Y := Y) (u := u) (ω := ω) (n := 0))

/-- Increasing the initial capital can only delay ruin. -/
theorem monotone_ruinTime (Y : ℕ → Ω → ℝ) : Monotone (ruinTime Y) := by
  intro u v huv ω
  exact hittingAfter_anti _ _ (Ioi_subset_Ioi huv) ω

/-- Before the time of ruin every partial sum is at most the initial capital. -/
theorem sum_le_of_lt_ruinTime (hn : (n : WithTop ℕ) < ruinTime Y u ω) :
    ∑ i ∈ Finset.range n, Y i ω ≤ u := by
  exact le_of_not_gt (notMem_of_lt_hittingAfter (u := fun n ω ↦
    ∑ i ∈ Finset.range n, Y i ω) hn (Nat.zero_le n))

/-- On the event of ruin, the stopped walk strictly exceeds the initial capital. -/
theorem lt_stoppedValue_ruinTime (h : ruinTime Y u ω ≠ ⊤) :
    u < stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (ruinTime Y u) ω := by
  exact hittingAfter_mem_set_of_ne_top (u := fun n ω ↦
    ∑ i ∈ Finset.range n, Y i ω) h

/-- Negative initial capital gives ruin immediately. -/
theorem ruinTime_of_neg (Y : ℕ → Ω → ℝ) {u : ℝ} (hu : u < 0) :
    ruinTime Y u = fun _ ↦ 0 := by
  ext ω
  exact ruinTime_eq_zero_iff.2 hu

/-- The zero walk never ruins nonnegative capital. -/
@[simp]
theorem ruinTime_zero {u : ℝ} (hu : 0 ≤ u) :
    ruinTime (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) u = fun _ ↦ ⊤ := by
  ext ω
  simp [hu]

variable [MeasurableSpace Ω]

/-- The probability that the partial sums of `Y` strictly exceed `u` at some time. -/
def ruinProb (P : Measure Ω) (Y : ℕ → Ω → ℝ) (u : ℝ) : ℝ≥0∞ :=
  P {ω | ∃ n, u < ∑ i ∈ Finset.range n, Y i ω}

lemma ruinProb_def (P : Measure Ω) (Y : ℕ → Ω → ℝ) (u : ℝ) :
    ruinProb P Y u = P {ω | ∃ n, u < ∑ i ∈ Finset.range n, Y i ω} := (rfl)

/-- Ruin probability is the measure of the event that the time of ruin is finite. -/
theorem ruinProb_eq_measure_ruinTime_ne_top (P : Measure Ω) (Y : ℕ → Ω → ℝ) (u : ℝ) :
    ruinProb P Y u = P {ω | ruinTime Y u ω ≠ ⊤} := by
  simp only [ruinProb_def, ruinTime_ne_top_iff]

/-- Ruin probability is nonincreasing in the initial capital. -/
theorem antitone_ruinProb (P : Measure Ω) (Y : ℕ → Ω → ℝ) : Antitone (ruinProb P Y) := by
  intro u v huv
  exact measure_mono fun ω ⟨n, hn⟩ ↦ ⟨n, huv.trans_lt hn⟩

/-- At negative initial capital the ruin event has full measure. In particular its probability
is one on a probability space, without any assumptions on the increments. -/
@[simp]
theorem ruinProb_of_neg (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    {u : ℝ} (hu : u < 0) : ruinProb P Y u = P univ := by
  rw [ruinProb_eq_measure_ruinTime_ne_top, ruinTime_of_neg Y hu]
  simp

/-- The zero walk has zero ruin probability at every nonnegative capital. -/
@[simp]
theorem ruinProb_zero (P : Measure Ω) {u : ℝ} (hu : 0 ≤ u) :
    ruinProb P (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) u = 0 := by
  rw [ruinProb_eq_measure_ruinTime_ne_top, ruinTime_zero hu]
  simp

/-- For nonnegative capital, ruin is the strict tail of the supremum of the nonnegative parts
of the walk, taken in `[0, ∞]`. The value at time zero ensures this is the supremum of the walk;
no boundedness assumption is needed. -/
theorem ruinProb_eq_measure_iSup (P : Measure Ω) (Y : ℕ → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ruinProb P Y u = P {ω | ENNReal.ofReal u <
      ⨆ n, ENNReal.ofReal (∑ i ∈ Finset.range n, Y i ω)} := by
  simp only [ruinProb_def, lt_iSup_iff, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu]

/-- With measurable increments, the strict ruin event is measurable. -/
theorem measurableSet_ruin (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (u : ℝ) :
    MeasurableSet {ω | ∃ n, u < ∑ i ∈ Finset.range n, Y i ω} := by
  simpa only [ofPred_exists] using MeasurableSet.iUnion fun n ↦
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ hY i)

/-- The time of ruin is a stopping time for the natural filtration of the partial sums.
At time `n`, this filtration observes only increments with index less than `n`. -/
theorem isStoppingTime_ruinTime (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (u : ℝ) :
    IsStoppingTime (Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (fun n ↦ (Finset.measurable_sum _ fun i _ ↦ hY i).stronglyMeasurable)) (ruinTime Y u) := by
  exact (Filtration.stronglyAdapted_natural _).adapted.isStoppingTime_hittingAfter
    measurableSet_Ioi

end TauCeti.Probability
