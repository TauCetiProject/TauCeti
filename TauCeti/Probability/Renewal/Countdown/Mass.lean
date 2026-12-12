/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Countdown.Basic
public import TauCeti.Probability.Renewal.Nat

/-!
# Renewal masses as countdown return probabilities

For a reset law `μ` on `ℕ`, the countdown chain has positive gap law `μ.map Nat.succ`.
Its time-`n` transition mass at zero, when started at zero, equals the renewal mass at `n`
for that gap law. Both quantities solve the same finite renewal recursion
(`MeasureTheory.Measure.renewalMeasure_map_succ_apply_succ`). For probability reset laws this is
a return probability. No moment assumption or aperiodicity is needed.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter XI.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- A countdown chain cannot return to zero before its initial countdown is finished. -/
theorem countdownKernel_pow_apply_zero_of_lt (μ : Measure ℕ) {n j : ℕ} (hn : n < j) :
    (μ.countdownKernel ^ n) j {0} = 0 := by
  rw [countdownKernel_pow_apply_of_le μ hn.le]
  simp [Nat.sub_ne_zero_of_lt hn]

/-- Decomposing at the first reset gives the finite renewal recursion for the countdown
chain's zero-state transition masses. -/
theorem countdownKernel_pow_succ_apply_zero (μ : Measure ℕ) (n : ℕ) :
    (μ.countdownKernel ^ (n + 1)) 0 {0} =
      ∑ j ∈ Finset.range (n + 1), μ {j} * (μ.countdownKernel ^ (n - j)) 0 {0} := by
  conv_lhs =>
    rw [Nat.add_comm n 1, Kernel.pow_add_apply_eq_lintegral _ 1 n _ (measurableSet_singleton 0),
      pow_one, countdownKernel_zero, lintegral_countable']
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun j hj ↦ by
    have hjn : n < j := by simpa using hj
    simp [countdownKernel_pow_apply_zero_of_lt μ hjn])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have heq : n = j + (n - j) := by omega
  rw [heq, countdownKernel_pow_add_apply]
  simp [mul_comm]

/-- The renewal mass of positive integer gaps is the countdown chain's zero-state transition
mass. The artificial renewal at zero corresponds to the chain's initial state. -/
theorem renewalMeasure_map_succ_apply_singleton (μ : Measure ℕ) (n : ℕ) :
    (μ.map Nat.succ).renewalMeasure {n} = (μ.countdownKernel ^ n) 0 {0} := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [Kernel.one_def, Kernel.id_apply]
    | succ n =>
      rw [renewalMeasure_map_succ_apply_succ, countdownKernel_pow_succ_apply_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih (n - j) (by omega)]

/-- For any integer gap law without a zero atom, reset with the gap minus one. Its renewal
mass is the corresponding countdown zero-state transition mass, including time zero. -/
theorem renewalMeasure_apply_singleton_eq_countdownKernel_pow (ν : Measure ℕ)
    (hν : ν {0} = 0) (n : ℕ) :
    ν.renewalMeasure {n} = ((ν.map Nat.pred).countdownKernel ^ n) 0 {0} := by
  simpa only [map_succ_map_pred hν] using
    renewalMeasure_map_succ_apply_singleton (ν.map Nat.pred) n

end MeasureTheory.Measure
