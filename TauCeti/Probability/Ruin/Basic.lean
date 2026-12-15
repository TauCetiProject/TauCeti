/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.Basic.ENNReal.Real

/-!
# Ruin of an embedded random walk

For real increments `Y i`, the walk at time `n` is `∑ i ∈ Finset.range n, Y i`.
Ruin from capital `u` means that this sum strictly exceeds `u` at some time, including time
zero. We define its probability `ruinProb` and its first occurrence `ruinTime`, using Mathlib's
strict level-crossing time `MeasureTheory.leastGT`. In particular the time is `⊤` when ruin
never occurs.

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
  leastGT (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) u

lemma ruinTime_def : ruinTime Y u =
    leastGT (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) u := (rfl)

variable {Y u} {ω : Ω} {n : ℕ}

/-- Ruin never occurs exactly when every partial sum is at most the initial capital. -/
@[simp]
theorem ruinTime_eq_top_iff : ruinTime Y u ω = ⊤ ↔
    ∀ n, ∑ i ∈ Finset.range n, Y i ω ≤ u := by
  simp [ruinTime_def, leastGT, Function.hittingAfter_eq_top_iff]

/-- The time of ruin is finite exactly on the strict ruin event. -/
theorem ruinTime_ne_top_iff : ruinTime Y u ω ≠ ⊤ ↔
    ∃ n, u < ∑ i ∈ Finset.range n, Y i ω := by
  simp [ruinTime_eq_top_iff]

/-- Ruin has occurred by time `n` exactly when one of the first `n + 1` partial sums exceeds
the capital. -/
theorem ruinTime_le_iff : ruinTime Y u ω ≤ n ↔
    ∃ k ≤ n, u < ∑ i ∈ Finset.range k, Y i ω := by
  have h := leastGT_lt_iff (f := fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
    (r := u) (t := n + 1) (ω := ω)
  rw [WithTop.lt_iff_exists_coe] at h
  simpa only [WithTop.coe_lt_coe, Nat.lt_succ_iff, ← WithTop.le_coe_iff,
    ← ruinTime_def, Nat.cast_withTop] using h

/-- Ruin occurs at time zero exactly when the initial capital is negative. -/
@[simp]
theorem ruinTime_eq_zero_iff : ruinTime Y u ω = 0 ↔ u < 0 := by
  simpa using (ruinTime_le_iff (Y := Y) (u := u) (ω := ω) (n := 0))

/-- Increasing the initial capital can only delay ruin. -/
theorem monotone_ruinTime (Y : ℕ → Ω → ℝ) : Monotone (ruinTime Y) := by
  intro u v huv ω
  simp only [ruinTime_def, leastGT]
  exact Function.hittingAfter_set_antitone (fun n ↦ ∑ i ∈ Finset.range n, Y i ω) ⊥
    (Ioi_subset_Ioi huv)

/-- Before the time of ruin every partial sum is at most the initial capital. -/
theorem sum_le_of_lt_ruinTime (hn : (n : WithTop ℕ) < ruinTime Y u ω) :
    ∑ i ∈ Finset.range n, Y i ω ≤ u := by
  rw [ruinTime_def, leastGT] at hn
  exact le_of_not_gt (Function.notMem_of_lt_hittingAfter (f := fun n ↦
    ∑ i ∈ Finset.range n, Y i ω) bot_le hn)

/-- On the event of ruin, the stopped walk strictly exceeds the initial capital. -/
theorem lt_stoppedValue_ruinTime (h : ruinTime Y u ω ≠ ⊤) :
    u < stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (ruinTime Y u) ω := by
  exact Function.hittingAfter_mem_of_ne_top (f := fun n ↦
    ∑ i ∈ Finset.range n, Y i ω) h

/-- Ruin happens at time `n + 1` exactly when the partial sums up to time `n` are at most the
initial capital and the partial sum at time `n + 1` exceeds it. -/
theorem ruinTime_eq_add_one_iff : ruinTime Y u ω = ((n + 1 : ℕ) : WithTop ℕ) ↔
    (∀ j ≤ n, ∑ i ∈ Finset.range j, Y i ω ≤ u) ∧ u < ∑ i ∈ Finset.range (n + 1), Y i ω := by
  constructor
  · intro h
    have hle (j : ℕ) (hj : j ≤ n) : ∑ i ∈ Finset.range j, Y i ω ≤ u :=
      sum_le_of_lt_ruinTime (by rw [h]; exact_mod_cast Nat.lt_succ_of_le hj)
    obtain ⟨k, hk, hk'⟩ := ruinTime_le_iff.1 h.le
    refine ⟨hle, ?_⟩
    rcases Nat.lt_or_ge k (n + 1) with hkn | hkn
    · exact absurd hk' (not_lt.2 (hle k (Nat.lt_succ_iff.1 hkn)))
    · rwa [le_antisymm hk hkn] at hk'
  · rintro ⟨hle, hlt⟩
    refine le_antisymm (ruinTime_le_iff.2 ⟨n + 1, le_rfl, hlt⟩) (not_lt.1 fun hτ ↦ ?_)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hτ)
    rw [← hm, Nat.cast_withTop, WithTop.coe_lt_coe] at hτ
    obtain ⟨k, hk, hk'⟩ := ruinTime_le_iff.1 hm.ge
    exact (hk'.trans_le (hle k (Nat.lt_succ_iff.1 (hk.trans_lt hτ)))).false

/-- Negative initial capital gives ruin immediately. -/
@[simp]
theorem ruinTime_of_neg (Y : ℕ → Ω → ℝ) {u : ℝ} (hu : u < 0) :
    ruinTime Y u = fun _ ↦ 0 := by
  ext ω
  exact ruinTime_eq_zero_iff.2 hu

/-- The zero walk never ruins nonnegative capital. -/
@[simp]
theorem ruinTime_zero {u : ℝ} (hu : 0 ≤ u) :
    ruinTime (0 : ℕ → Ω → ℝ) u = fun _ ↦ ⊤ := by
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

/-- The ruin probability depends on the increments only up to null sets, with no measurability
assumed. -/
theorem ruinProb_congr_ae {P : Measure Ω} {Y Y' : ℕ → Ω → ℝ} (h : ∀ i, Y i =ᵐ[P] Y' i) :
    ruinProb P Y = ruinProb P Y' := by
  funext u
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [ae_all_iff.2 h] with ω hω
  simp only [hω]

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
    ruinProb P (0 : ℕ → Ω → ℝ) u = 0 := by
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

/-- With almost everywhere measurable increments, the strict ruin event is null measurable. -/
theorem nullMeasurableSet_ruin {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hY : ∀ i, AEMeasurable (Y i) P)
    (u : ℝ) : NullMeasurableSet {ω | ∃ n, u < ∑ i ∈ Finset.range n, Y i ω} P := by
  simpa only [ofPred_exists] using NullMeasurableSet.iUnion fun n ↦
    nullMeasurableSet_lt aemeasurable_const (Finset.aemeasurable_fun_sum _ fun i _ ↦ hY i)

/-- The time of ruin is a stopping time for the natural filtration of the partial sums.
At time `n`, this filtration observes only increments with index less than `n`. -/
theorem isStoppingTime_ruinTime (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (u : ℝ) :
    IsStoppingTime (Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (fun n ↦ (Finset.measurable_sum _ fun i _ ↦ hY i).stronglyMeasurable)) (ruinTime Y u) := by
  exact (Filtration.stronglyAdapted_natural _).isStoppingTime_leastGT u

/-- With measurable increments, the event that ruin has occurred by time `n` is measurable. -/
theorem measurableSet_ruinTime_le (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (u : ℝ)
    (n : ℕ) : MeasurableSet {ω | ruinTime Y u ω ≤ n} :=
  Filtration.le _ n _ ((isStoppingTime_ruinTime Y hY u).measurableSet_le n)

/-- With measurable increments, the walk stopped at the time of ruin is measurable. -/
theorem measurable_stoppedValue_ruinTime (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (u : ℝ) : Measurable (stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (ruinTime Y u)) :=
  have hτ := isStoppingTime_ruinTime Y hY u
  (measurable_stoppedValue (Filtration.stronglyAdapted_natural _
    ).isStronglyProgressive_of_discrete hτ).mono hτ.measurableSpace_le le_rfl

end TauCeti.Probability
