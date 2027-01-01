/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Secretary.Optimality
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.NumberTheory.Harmonic.Bounds

/-!
# Small and large secretary problems

Suppose the relative ranks are measurable, independent and uniform on their respective ranges.
In a nonempty pool the first candidate is almost surely a record, so rewarding any record
would make immediate stopping optimal. For the actual reward, the thresholds tie at two
candidates. For three through ten candidates the maximizing threshold is unique. At four
candidates the second threshold wins with probability `11 / 24`.

`TauCeti.Examples.secretaryThreshold_two_table` gives both winning probabilities for two
candidates, and `TauCeti.Examples.secretaryThreshold_secretaryValue_table` gives the exact optimal
thresholds and winning probabilities for three through ten candidates.

For larger pools the limit `1 / e ≈ 0.3678794` is visible.
`TauCeti.Examples.secretaryThreshold_large_table` gives the optimal thresholds `38`, `369` and
`367880` for `100`, `1000` and `10 ^ 6` candidates, read off from the general bounds on the
threshold, and `TauCeti.Examples.secretaryValue_large_table` gives the winning probabilities
`0.371043`, `0.368196` and `0.3678798`, rounded to the digits shown.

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

/-! ### Large pools -/

/-- The optimal threshold is `m` as soon as `m - 1` lies below the lower bound and `m` is at least
`(n - 1/2) / e + 1/2`. -/
private theorem secretaryThreshold_eq_of_lt_of_le {n m : ℕ}
    (h1 : (m : ℝ) - 1 < Real.exp (-1) * (n - 1 / 2) + 1 / 2 - 1 / (3 * n))
    (h2 : Real.exp (-1) * (n - 1 / 2) + 1 / 2 ≤ m) : secretaryThreshold n = m := by
  have hlo := h1.trans_le (exp_neg_one_mul_sub_half_add_sub_le_secretaryThreshold n)
  have hhi := secretaryThreshold_lt_exp_neg_one_mul_sub_half_add n
  have hlo' : m < secretaryThreshold n + 1 := by
    exact_mod_cast (by linarith : (m : ℝ) < secretaryThreshold n + 1)
  have hhi' : secretaryThreshold n < m + 1 := by
    exact_mod_cast (by linarith : (secretaryThreshold n : ℝ) < m + 1)
  omega

/-- The least optimal thresholds for `100`, `1000` and `10 ^ 6` candidates. -/
public theorem secretaryThreshold_large_table :
    secretaryThreshold 100 = 38 ∧ secretaryThreshold 1000 = 369 ∧
      secretaryThreshold (10 ^ 6) = 367880 := by
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  refine ⟨?_, ?_, ?_⟩ <;> apply secretaryThreshold_eq_of_lt_of_le <;> norm_num <;> linarith

/-- The winning probability of the threshold `a + 2` as a harmonic difference. -/
private theorem thresholdWinProb_add_two {a b : ℕ} (hab : a ≤ b) :
    thresholdWinProb (b + 1) (a + 2) =
      ((a : ℝ) + 1) / (b + 1) * ((harmonic b : ℝ) - harmonic a) := by
  rw [thresholdWinProb_eq_sum_Ico (by omega), cast_harmonic_sub_harmonic_eq_sum_Ioc hab,
    show a + 2 - 1 = a + 1 by omega, Ico_add_one_add_one_eq_Ioc]
  push_cast
  ring

/-- Numerical bounds on a harmonic difference close to `1`, from the midpoint bounds and the
bounds `2 (x - 1) / (x + 1) ≤ log x ≤ x - 1` at `x = (2b + 1) / (2a + 1) / e`. -/
private theorem harmonic_sub_harmonic_mem_Icc {a b : ℕ} {l u : ℝ} (hl : 1 ≤ l)
    (hlx : l ≤ (2 * b + 1) / (2 * a + 1) * Real.exp (-1))
    (hxu : (2 * b + 1) / (2 * a + 1) * Real.exp (-1) ≤ u) :
    (harmonic b : ℝ) - harmonic a ∈
      Set.Icc (1 + 2 * (l - 1) / (l + 1) - 1 / (6 * (2 * (a : ℝ) + 1) ^ 2)) u := by
  have hab : a ≤ b := by
    have h1 : 1 ≤ (2 * (b : ℝ) + 1) / (2 * a + 1) :=
      (hl.trans hlx).trans (mul_le_of_le_one_right (by positivity) (by simp))
    rw [one_le_div (by positivity)] at h1
    exact_mod_cast (by linarith : (a : ℝ) ≤ b)
  have hlog : Real.log ((2 * b + 1) / (2 * a + 1)) =
      1 + Real.log ((2 * b + 1) / (2 * a + 1) * Real.exp (-1)) := by
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    ring
  constructor
  · have h := log_two_mul_add_one_div_sub_le_harmonic_sub_harmonic hab
    have hl' := (Real.two_mul_sub_one_div_add_one_le_log hl).trans
      (Real.log_le_log (by linarith) hlx)
    have hB : 0 ≤ 1 / (2 * (b : ℝ) + 1) ^ 2 := by positivity
    have hu : 1 / (6 * (2 * (a : ℝ) + 1) ^ 2) = 1 / (2 * (a : ℝ) + 1) ^ 2 / 6 := by field_simp
    rw [hu]
    linarith
  · have h := harmonic_sub_harmonic_le_log_two_mul_add_one_div hab
    have hu' := Real.log_le_sub_one_of_pos
      (x := (2 * b + 1) / (2 * a + 1) * Real.exp (-1)) (by positivity)
    linarith

/-- The optimal winning probabilities for `100`, `1000` and `10 ^ 6` candidates, rounded to six,
six and seven decimals. -/
public theorem secretaryValue_large_table :
    |secretaryValue 100 - 0.371043| < 5e-7 ∧ |secretaryValue 1000 - 0.368196| < 5e-7 ∧
      |secretaryValue (10 ^ 6) - 0.3678798| < 5e-8 := by
  obtain ⟨h1, h2, h3⟩ := secretaryThreshold_large_table
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  refine ⟨?_, ?_, ?_⟩
  · -- For `100` candidates the sum is evaluated exactly.
    rw [secretaryValue_def, h1, thresholdWinProb_eq_sum_Ico (by norm_num), abs_lt,
      sum_Ico_eq_sum_range]
    norm_num [sum_range_succ]
  · have h := harmonic_sub_harmonic_mem_Icc (a := 367) (b := 999)
      (l := 1.00053197) (u := 1.00053198) (by norm_num) (by norm_num; linarith)
      (by norm_num; linarith)
    rw [secretaryValue_def, h2, thresholdWinProb_add_two (a := 367) (b := 999) (by norm_num),
      abs_lt]
    generalize (harmonic 999 : ℝ) - harmonic 367 = x at h ⊢
    norm_num at h ⊢
    constructor <;> linarith [h.1, h.2]
  · have h := harmonic_sub_harmonic_mem_Icc (a := 367878) (b := 999999)
      (l := 1.000002058) (u := 1.000002059) (by norm_num) (by norm_num; linarith)
      (by norm_num; linarith)
    rw [secretaryValue_def, h3,
      show (10 : ℕ) ^ 6 = 999999 + 1 by norm_num,
      thresholdWinProb_add_two (a := 367878) (b := 999999) (by norm_num), abs_lt]
    generalize (harmonic 999999 : ℝ) - harmonic 367878 = x at h ⊢
    norm_num at h ⊢
    constructor <;> linarith [h.1, h.2]

end TauCeti.Examples
