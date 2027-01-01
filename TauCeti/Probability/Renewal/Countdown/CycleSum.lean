/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.EntranceSum
public import TauCeti.Probability.Renewal.Countdown.Returns
import Mathlib.Probability.IdentDistrib
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Entrance and cycle sums of the countdown chain

The countdown chain with reset law `μ` on `ℕ` moves from `j + 1` to `j`, and from `0` to a state
with law `μ`. Its paths are deterministic between resets, so sums along its return cycles from `0`
are explicit. Along almost every path, the sum of `h` before the first entrance to `0` is
`h 1 + ⋯ + h (X_0)`, and the sum of `h` before the first positive time at `0` is
`h (X_0) + (h 1 + ⋯ + h (X_1))`. For the chain started at `0`, where `X_1` has law `μ`, the cycle
sum therefore has the law of `h 0 + ⋯ + h J` for `J` with law `μ`, and it is in `Lᵠ` exactly when
this function of `J` is.

## Main statements

* `MeasureTheory.Measure.ae_entranceSum_zero_countdownKernel` and
  `MeasureTheory.Measure.ae_cycleSum_zero_countdownKernel`: the entrance and cycle sums along almost
  every path.
* `MeasureTheory.Measure.hasLaw_cycleSum_zero_countdownKernel`: the law of the cycle sum from `0`.
* `MeasureTheory.Measure.memLp_cycleSum_zero_countdownKernel_iff`: its `Lᵠ` membership.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter XI, the residual-life chain for arithmetic renewals.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- Along a path that counts down from its state `ω m` at time `m`, the sum of `h` over the times
`m, …, m + ω m - 1` is `h 1 + ⋯ + h (ω m)`. -/
private theorem sum_range_apply_add_of_countdown {ω : ℕ → ℕ} {m : ℕ}
    (hω : ∀ k ≤ ω m, ω (m + k) = ω m - k) (h : ℕ → M) :
    ∑ k ∈ range (ω m), h (ω (m + k)) = ∑ k ∈ range (ω m), h (k + 1) := by
  rw [Finset.sum_congr rfl fun k hk => congrArg h (hω k (mem_range.1 hk).le)]
  simpa only [zero_add] using Finset.sum_range_add_sub_eq h 0 (ω m)

/-- Along almost every path of the countdown chain, for every initial measure, the sum of `h`
before the first entrance to zero is `h 1 + ⋯ + h (X 0)`. -/
theorem ae_entranceSum_zero_countdownKernel (ν : Measure ℕ) (h : ℕ → M) :
    ∀ᵐ ω ∂markovChainLaw ν μ.countdownKernel,
      entranceSum 0 h ω = ∑ k ∈ range (ω 0), h (k + 1) := by
  filter_upwards [μ.ae_hittingAfter_countdownKernel ν 0,
    μ.ae_forall_apply_add_countdownKernel ν] with ω hT hω
  rw [zero_add] at hT
  rw [entranceSum_of_hittingAfter_eq hT, ← sum_range_apply_add_of_countdown (hω 0)]
  simp only [zero_add]

/-- Along almost every path of the countdown chain, for every initial measure, the sum of `h`
before the first positive time at zero is `h (X 0) + (h 1 + ⋯ + h (X 1))`. -/
theorem ae_cycleSum_zero_countdownKernel (ν : Measure ℕ) (h : ℕ → M) :
    ∀ᵐ ω ∂markovChainLaw ν μ.countdownKernel,
      cycleSum 0 h ω = h (ω 0) + ∑ k ∈ range (ω 1), h (k + 1) := by
  filter_upwards [μ.ae_hittingAfter_countdownKernel ν 1,
    μ.ae_forall_apply_add_countdownKernel ν] with ω hT hω
  rw [add_comm] at hT
  rw [cycleSum_of_hittingAfter_eq hT, sum_range_succ', add_comm (h (ω 0)),
    ← sum_range_apply_add_of_countdown (hω 1)]
  simp only [add_comm 1]

/-- For the countdown chain started at zero, the cycle sum of `h` has the law of
`h 0 + ⋯ + h J`, where `J` has the reset law. -/
theorem hasLaw_cycleSum_zero_countdownKernel [MeasurableSpace M] (h : ℕ → M) :
    HasLaw (cycleSum 0 h) (μ.map fun j => ∑ k ∈ range (j + 1), h k)
      (markovChainLaw (dirac 0) μ.countdownKernel) := by
  have heval : HasLaw (fun ω : ℕ → ℕ => ω 1) μ (markovChainLaw (dirac 0) μ.countdownKernel) :=
    ⟨(measurable_pi_apply 1).aemeasurable,
      (markovChainLaw_dirac_map_eval_one _ 0).trans μ.countdownKernel_zero⟩
  refine ((hasLaw_map (measurable_of_countable fun j : ℕ =>
    ∑ k ∈ range (j + 1), h k).aemeasurable).fun_comp heval).congr ?_
  filter_upwards [μ.ae_cycleSum_zero_countdownKernel (dirac 0) h,
    markovChainLaw_dirac_ae_apply_zero μ.countdownKernel 0] with ω hω h0
  rw [hω, h0, sum_range_succ', add_comm]

end Sums

/-- For the countdown chain started at zero, the cycle sum of `h` is in `Lᵠ` exactly when
`h 0 + ⋯ + h j` is, as a function of `j`, for the reset law. -/
theorem memLp_cycleSum_zero_countdownKernel_iff {E : Type*} [NormedAddCommGroup E] (h : ℕ → E)
    {q : ℝ≥0∞} :
    MemLp (cycleSum 0 h) q (markovChainLaw (dirac 0) μ.countdownKernel) ↔
      MemLp (fun j => ∑ k ∈ range (j + 1), h k) q μ := by
  borelize E
  exact ((μ.hasLaw_cycleSum_zero_countdownKernel h).identDistrib
    (hasLaw_map (measurable_of_countable _).aemeasurable)).memLp_iff

end MeasureTheory.Measure
