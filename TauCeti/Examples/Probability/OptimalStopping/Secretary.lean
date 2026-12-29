/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Secretary.Optimality

/-!
# Small secretary problems

Suppose the relative ranks are measurable, independent and uniform on their respective ranges.
In a nonempty pool the first candidate is almost surely a record, so rewarding any record
would make immediate stopping optimal. For the actual reward, the thresholds tie at two
candidates. For three through ten candidates the maximizing threshold is unique. At four
candidates the second threshold wins with probability `11 / 24`.

`TauCeti.Examples.secretaryThreshold_two_table` gives both winning probabilities for two
candidates, and `TauCeti.Examples.secretaryThreshold_secretaryValue_table` gives the exact optimal
thresholds and winning probabilities for three through ten candidates.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, p. 2.3, for the table
  through eight candidates.
-/

open Finset MeasureTheory

namespace TauCeti.Examples

section FirstCandidate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {R : ℕ → Ω → ℕ}

-- Rewarding a record without checking for later records gives one at time zero.
example (h : IsRelativeRanks μ n R) (hn : n ≠ 0) (hm : NullMeasurableSet {ω | R 0 ω = 0} μ) :
    ∫ ω, stoppedValue (fun i ↦ {ω | R i ω = 0}.indicator (1 : Ω → ℝ))
      (fun _ ↦ WithTop.some 0) ω ∂μ = 1 := by
  have := h.isProbabilityMeasure
  rw [stoppedValue_const]
  apply integral_eq_const
  filter_upwards [h.ae_rank_zero_eq_zero hn hm] with ω hω
  simp [hω]

end FirstCandidate

-- With a single candidate the rule takes the only candidate.
example : secretaryThreshold 1 = 1 ∧ secretaryValue 1 = 1 := by simp

/-- With two candidates, both threshold rules win half the time. The least optimal threshold is
one. -/
public theorem secretaryThreshold_two_table :
    secretaryThreshold 2 = 1 ∧ thresholdWinProb 2 1 = 1 / 2 ∧ thresholdWinProb 2 2 = 1 / 2 ∧
      secretaryValue 2 = 1 / 2 := by
  have ht : secretaryThreshold 2 = 1 := by
    refine le_antisymm ((secretaryThreshold_le_iff le_rfl).mpr ?_) (one_le_secretaryThreshold 2)
    norm_num
  norm_num [secretaryValue_def, ht]

-- The four threshold rules for four candidates.
example : thresholdWinProb 4 1 = 1 / 4 ∧ thresholdWinProb 4 2 = 11 / 24 ∧
    thresholdWinProb 4 3 = 5 / 12 ∧ thresholdWinProb 4 4 = 1 / 4 := by
  norm_num [thresholdWinProb_of_ne_one, sum_Icc_succ_top]

/-- The least optimal thresholds and the exact winning probabilities for three to ten candidates. -/
public theorem secretaryThreshold_secretaryValue_table :
    (secretaryThreshold 3 = 2 ∧ secretaryValue 3 = 1 / 2) ∧
    (secretaryThreshold 4 = 2 ∧ secretaryValue 4 = 11 / 24) ∧
    (secretaryThreshold 5 = 3 ∧ secretaryValue 5 = 13 / 30) ∧
    (secretaryThreshold 6 = 3 ∧ secretaryValue 6 = 77 / 180) ∧
    (secretaryThreshold 7 = 3 ∧ secretaryValue 7 = 29 / 70) ∧
    (secretaryThreshold 8 = 4 ∧ secretaryValue 8 = 459 / 1120) ∧
    (secretaryThreshold 9 = 4 ∧ secretaryValue 9 = 341 / 840) ∧
    (secretaryThreshold 10 = 4 ∧ secretaryValue 10 = 3349 / 8400) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply (and_iff_left_of_imp ?_).mpr
    · apply le_antisymm
      · rw [secretaryThreshold_le_iff (by decide)]
        norm_num [sum_Icc_succ_top]
      · apply Nat.succ_le_of_lt
        rw [lt_secretaryThreshold_iff (by decide)]
        norm_num [sum_Icc_succ_top]
    · intro ht
      rw [secretaryValue_def, ht, thresholdWinProb_of_ne_one (by decide)]
      norm_num [sum_Icc_succ_top]

-- Unlike the two-candidate tie, the maximizing threshold is unique in each row.
example : ∀ n ∈ Set.Icc 3 10, ∀ r ∈ Set.Icc 1 n,
    thresholdWinProb n r = secretaryValue n → r = secretaryThreshold n := by
  rintro n ⟨hn, hn'⟩ r hr hwin
  have ht : secretaryThreshold n ≤ r := (isLeast_secretaryThreshold (by omega)).2 ⟨hr, hwin⟩
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) ht
  -- By monotonicity, it suffices to check a strict drop at the next threshold.
  have hs := Nat.succ_le_of_lt h
  have hle := antitoneOn_thresholdWinProb n ⟨Nat.le_succ _, hs.trans hr.2⟩ ⟨ht, hr.2⟩ hs
  rw [hwin] at hle
  interval_cases n <;>
    norm_num [secretaryThreshold_secretaryValue_table, thresholdWinProb_of_ne_one,
      sum_Icc_succ_top] at hle

end TauCeti.Examples
