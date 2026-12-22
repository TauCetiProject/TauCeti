/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Combinatorics.Enumerative.ExcursionProcess
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Partial sums along a path from averages over its return cycles

Fix a state `x` that a path `w : ℕ → α` visits infinitely often, and write
`N_n = visitCount w x n` for the number of visits at the times `k < n`. Cutting the path at its
visits to `x`, the partial sum `∑_{k < n} h (w k)` of an observable is, up to the sum before the
first visit and a part of one return cycle, the sum of `h` over the first `N_n` return cycles. So
if the averages of the cycle sums of `h` converge to `L`, and those of `‖h‖` converge at all, then

```text
(1 / N_n) ∑_{k < n} h (w k)  →  L.
```

This is the deterministic half of the ratio limit theorem for Markov chains,
`ProbabilityTheory.Kernel.IsRecurrent.ae_tendsto_inv_visitCount_smul_sum`, where the strong law
supplies the convergence of the cycle averages.

## Main statements

* `TauCeti.Probability.tendsto_inv_visitCount_smul_sum_of_tendsto`: convergent averages of the
  cycle sums of `h` and of `‖h‖` give the convergence of `(1 / N_n) ∑_{k < n} h (w k)`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.5.
-/

public section

open Filter Finset

open scoped Topology

namespace TauCeti.Probability

variable {α E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : α} {w : ℕ → α}

/-- **The ratio limit along one path.** Let a path visit `x` infinitely often, and let the
averages of the sums of `h` and of `‖h‖` over its successive return cycles converge, to `L` and to
some real number. Then the sum of `h` over the times before `n`, divided by the number of visits
to `x` before `n`, tends to `L`. The path need not start at `x`. -/
theorem tendsto_inv_visitCount_smul_sum_of_tendsto (hw : {n | w n = x}.Infinite) {h : α → E}
    {L : E} {L' : ℝ}
    (hL : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ • ∑ i ∈ range j, (h x + ((excursion w x i).map h).sum))
      atTop (𝓝 L))
    (hL' : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ •
      ∑ i ∈ range j, (‖h x‖ + ((excursion w x i).map fun y => ‖h y‖).sum)) atTop (𝓝 L')) :
    Tendsto (fun n => (visitCount w x n : ℝ)⁻¹ • ∑ k ∈ range n, h (w k)) atTop (𝓝 L) := by
  set N := visitCount w x
  have hN : Tendsto N atTop atTop := tendsto_visitCount_atTop_of_infinite hw
  have hinv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  -- The sums up to the successive visits, divided by the index, converge: the sum before the
  -- first visit is a constant and disappears in the limit.
  have hA := (hinv.smul_const (∑ k ∈ range (visitTime w x 0), h (w k))).add hL
  have hT := (hinv.smul_const (∑ k ∈ range (visitTime w x 0), ‖h (w k)‖)).add hL'
  rw [zero_smul, zero_add] at hA hT
  replace hA : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ • ∑ k ∈ range (visitTime w x j), h (w k)) atTop
      (𝓝 L) := hA.congr fun j => by
    rw [sum_range_visitTime_eq_add_sum_excursion (exists_visitCount_of_infinite hw j) h,
      smul_add]
  replace hT : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ * ∑ k ∈ range (visitTime w x j), ‖h (w k)‖) atTop
      (𝓝 L') := hT.congr fun j => by
    rw [sum_range_visitTime_eq_add_sum_excursion (exists_visitCount_of_infinite hw j)
      (fun y => ‖h y‖), mul_add, smul_eq_mul, smul_eq_mul]
  -- The sum of `‖h‖` over the last completed cycle is negligible against the index.
  have hT' := (tendsto_inv_mul_iff_of_abs_sub_succ_le
    (a := fun j => ∑ k ∈ range (visitTime w x (j - 1)), ‖h (w k)‖) (C := 0) (by simp)).mp hT
  have hcycle : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ * (∑ k ∈ range (visitTime w x j), ‖h (w k)‖ -
      ∑ k ∈ range (visitTime w x (j - 1)), ‖h (w k)‖)) atTop (𝓝 0) := by
    simpa only [mul_sub, sub_self] using hT.sub hT'
  -- Between the visits indexed `N n - 1` and `N n`, the partial sum at time `n` differs from the
  -- sum up to the visit indexed `N n` by at most the sum of `‖h‖` over that cycle.
  have hle : ∀ᶠ n in atTop, ‖∑ k ∈ range (visitTime w x (N n)), h (w k) - ∑ k ∈ range n, h (w k)‖
      ≤ ∑ k ∈ range (visitTime w x (N n)), ‖h (w k)‖ -
        ∑ k ∈ range (visitTime w x (N n - 1)), ‖h (w k)‖ := by
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have h1 : visitTime w x (N n - 1) < n :=
      visitTime_lt_of_lt_visitCount (show N n - 1 < N n by omega)
    have h2 : n ≤ visitTime w x (N n) := by
      classical
      simpa only [N, visitTime_def, visitCount_eq_count] using Nat.le_nth_count hw n
    rw [← sum_range_add_sum_Ico _ h2, add_sub_cancel_left,
      ← sum_range_add_sum_Ico _ (h1.le.trans h2), add_sub_cancel_left]
    exact (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h1.le) fun _ _ _ => norm_nonneg _)
  have herr : Tendsto (fun n => (N n : ℝ)⁻¹ • (∑ k ∈ range (visitTime w x (N n)), h (w k) -
      ∑ k ∈ range n, h (w k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hcycle.comp hN)
    filter_upwards [hle] with n hn
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  simpa only [Function.comp_apply, smul_sub, sub_sub_cancel, sub_zero] using (hA.comp hN).sub herr

end TauCeti.Probability
