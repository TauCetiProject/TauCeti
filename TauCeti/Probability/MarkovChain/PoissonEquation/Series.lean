/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import TauCeti.Probability.MarkovChain.Period
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.BigOperators.Module
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.PoissonEquation.Mixing

/-!
# The fundamental matrix as a series

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, stationary
probability `π`, stationary matrix `Π` and fundamental matrix `Z = (1 - P + Π)⁻¹ - Π`. If `κ` is
irreducible and aperiodic, then `Σ_t (P ^ t - Π) = Z`. For a periodic chain the terms do not tend to
`0`, but the Cesàro means of the partial sums still converge to `Z`:
`Σ_{t < n} (1 - t / n) (P ^ t - Π) → Z`. This needs only that `1 - P + Π` is invertible, as it is
for every irreducible chain.

## Implementation notes

For an aperiodic chain the rows of `P ^ t` converge to `π`, so the mixing time `t_mix(1/4)` is
finite and the series is the one summed in
`ProbabilityTheory.Kernel.hasSum_transitionMatrix_pow_sub_stationaryMatrix`.

The Cesàro form needs no convergence theorem. With `A = 1 - P + Π`, which is invertible, and
`Q_t = P ^ t - Π`, one has `A Q_t = Q_t - Q_{t + 1}`. Hence `A` maps the Cesàro mean to
`Q_0 - n⁻¹ Σ_{t < n} Q_{t + 1}` and `Σ_{t < n} Q_{t + 1}` to `Q_1 - Q_{n + 1}`, which is bounded.

## Main results

* `ProbabilityTheory.Kernel.Invariant.hasSum_fundamentalMatrix`: `Σ_t (P ^ t - Π) = Z` for an
  irreducible aperiodic chain.
* `ProbabilityTheory.Kernel.Invariant.tendsto_cesaro_fundamentalMatrix_of_isUnit`: the Cesàro form,
  whenever `1 - P + Π` is invertible.
* `ProbabilityTheory.Kernel.Invariant.tendsto_cesaro_fundamentalMatrix`: the Cesàro form for every
  irreducible chain.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  Section 2.2.2, (2.6), where the sum defines the fundamental matrix and the Cesàro limit is used
  for periodic chains.
-/

public section

open MeasureTheory Filter Finset TauCeti.Probability
open scoped Matrix Topology

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S}
  [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π] [Fintype S] [DecidableEq S]

/-- **The fundamental matrix as a Cesàro limit.** If `π` is a stationary probability and
`1 - P + Π` is invertible, the Cesàro means `Σ_{t < n} (1 - t / n) (P ^ t - Π)` of the partial sums
of `Σ_t (P ^ t - Π)` converge to `Z`. The chain may be periodic and may have transient states. -/
theorem Invariant.tendsto_cesaro_fundamentalMatrix_of_isUnit (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    Tendsto (fun n : ℕ ↦ ∑ t ∈ range n,
        (1 - (t : ℝ) / n) • (κ.transitionMatrix ^ t - π.stationaryMatrix)) atTop
      (𝓝 (κ.fundamentalMatrix π)) := by
  set A := 1 - κ.transitionMatrix + π.stationaryMatrix with hAdef
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  set Q : ℕ → Matrix S S ℝ := fun t ↦ κ.transitionMatrix ^ t - π.stationaryMatrix
  have hstep (t : ℕ) : A * Q t = Q t - Q (t + 1) :=
    hπ.one_sub_transitionMatrix_add_stationaryMatrix_mul_pow_sub t
  -- The matrices `Q t` have entries of absolute value at most `1`.
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • Q (n + 1)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun x ↦ tendsto_pi_nhds.2 fun y ↦ ?_
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Matrix.smul_apply, norm_smul, norm_inv, Real.norm_natCast]
    exact mul_le_of_le_one_right (by positivity)
      ((abs_transitionMatrix_pow_sub_stationaryMatrix_apply_le (n + 1) x y).trans
        tvToStationary_le_one)
  have hsum (n : ℕ) : ∑ t ∈ range n, Q (t + 1) = A⁻¹ * (Q 1 - Q (n + 1)) := by
    rw [← sum_range_sub' (fun t ↦ Q (t + 1)), ← sum_congr rfl fun t _ ↦ hstep (t + 1), ← mul_sum,
      Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  have hmean : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ t ∈ range n, Q (t + 1)) atTop (𝓝 0) := by
    simp_rw [hsum, ← Matrix.mul_smul, smul_sub]
    simpa using (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Q 1)).sub
      hlim).const_mul A⁻¹
  have hZ : κ.fundamentalMatrix π = A⁻¹ * (Q 0 - 0) := by
    have hPi : A⁻¹ * π.stationaryMatrix = π.stationaryMatrix := by
      nth_rw 1 [← one_sub_transitionMatrix_add_stationaryMatrix_mul_stationaryMatrix κ π]
      exact Matrix.nonsing_inv_mul_cancel_left _ _ hdet
    rw [fundamentalMatrix_def, ← hAdef, sub_zero, show Q 0 = 1 - π.stationaryMatrix by simp [Q],
      mul_sub, mul_one, hPi]
  rw [hZ]
  refine ((tendsto_const_nhds.sub hmean).const_mul A⁻¹).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  -- `A` maps the Cesàro mean to `Q 0 - n⁻¹ Σ_{t < n} Q (t + 1)`, by summation by parts.
  rw [← sum_range_one_sub_div_smul_sub Q hn, ← sum_congr rfl fun t _ ↦ congrArg _ (hstep t)]
  simp_rw [← Matrix.mul_smul]
  rw [← mul_sum, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

variable [IsIrreducible Measure.count κ]

/-- **The fundamental matrix of an irreducible chain as a Cesàro limit.** The Cesàro means
`Σ_{t < n} (1 - t / n) (P ^ t - Π)` of the partial sums of `Σ_t (P ^ t - Π)` converge to `Z`. The
chain may be periodic. -/
theorem Invariant.tendsto_cesaro_fundamentalMatrix (hπ : κ.Invariant π) :
    Tendsto (fun n : ℕ ↦ ∑ t ∈ range n,
        (1 - (t : ℝ) / n) • (κ.transitionMatrix ^ t - π.stationaryMatrix)) atTop
      (𝓝 (κ.fundamentalMatrix π)) :=
  hπ.tendsto_cesaro_fundamentalMatrix_of_isUnit
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

/-- **The fundamental matrix as a series.** For an irreducible aperiodic chain with stationary
probability `π`, `Σ_t (P ^ t - Π) = Z`. -/
theorem Invariant.hasSum_fundamentalMatrix (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) :
    HasSum (fun t : ℕ ↦ κ.transitionMatrix ^ t - π.stationaryMatrix) (κ.fundamentalMatrix π) := by
  obtain ⟨T, hT⟩ := ENat.ne_top_iff_exists.1
    (hπ.mixingTime_ne_top hκ (one_div_pos.2 (zero_lt_four' ℝ)))
  exact (hasSum_transitionMatrix_pow_sub_stationaryMatrix hπ hT.ge).2

end ProbabilityTheory.Kernel
