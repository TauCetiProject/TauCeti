/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.Period
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.PoissonEquation.Mixing

/-!
# The fundamental matrix as a series

Let `κ` be an irreducible Markov kernel on a finite state space with transition matrix `P`,
stationary probability `π`, stationary matrix `Π` and fundamental matrix
`Z = (1 - P + Π)⁻¹ - Π`. If `κ` is aperiodic, then `Σ_t (P ^ t - Π) = Z`. For a periodic chain the
terms do not tend to `0`, but the Cesàro means of the partial sums still converge to `Z`:
`Σ_{t < n} (1 - t / n) (P ^ t - Π) → Z`.

## Implementation notes

For an aperiodic chain the rows of `P ^ t` converge to `π`, so the mixing time `t_mix(1/4)` is
finite and the series is the one summed in
`ProbabilityTheory.Kernel.hasSum_transitionMatrix_pow_sub_stationaryMatrix`.

The Cesàro form needs no convergence theorem. With `A = 1 - P + Π`, which is invertible, and
`Q_t = P ^ t - Π`, one has `A Q_t = Q_t - Q_{t + 1}`. Hence `A` maps the Cesàro mean to
`Q_0 - n⁻¹ Σ_{t < n} Q_{t + 1}` and `Σ_{t < n} Q_{t + 1}` to `Q_1 - Q_{n + 1}`, which is bounded.

## Main results

* `ProbabilityTheory.Kernel.Invariant.mixingTime_ne_top`: an irreducible aperiodic chain on a
  finite state space has a finite mixing time at every level `ε > 0`.
* `ProbabilityTheory.Kernel.Invariant.hasSum_fundamentalMatrix`: `Σ_t (P ^ t - Π) = Z` for an
  irreducible aperiodic chain.
* `ProbabilityTheory.Kernel.Invariant.tendsto_cesaro_fundamentalMatrix`: the Cesàro form, for every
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
  [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]

/-- An irreducible aperiodic chain on a finite state space has a finite mixing time `t_mix(ε)` at
every level `ε > 0`. -/
theorem Invariant.mixingTime_ne_top [Finite S] (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) {ε : ℝ}
    (hε : 0 < ε) : κ.mixingTime π ε ≠ ⊤ := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  have hev : ∀ᶠ t : ℕ in atTop, ∀ x, tvDist ((κ ^ t) x) π / 2 ≤ ε := by
    refine eventually_all.2 fun x ↦ ?_
    have h := hπ.tendsto_tvDist_pow_comp hκ (Measure.dirac x)
    filter_upwards [h.eventually_le_const (mul_pos two_pos hε)] with t ht
    rw [Measure.dirac_bind (Kernel.measurable _)] at ht
    linarith
  obtain ⟨t, ht⟩ := hev.exists
  exact ((mixingTime_le_of_tvToStationary_le (tvToStationary_le_iff.2 ht)).trans_lt
    (ENat.natCast_lt_top t)).ne

variable [Fintype S] [DecidableEq S]

/-- **The fundamental matrix as a series.** For an irreducible aperiodic chain with stationary
probability `π`, `Σ_t (P ^ t - Π) = Z`. -/
theorem Invariant.hasSum_fundamentalMatrix (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) :
    HasSum (fun t : ℕ ↦ κ.transitionMatrix ^ t - π.stationaryMatrix) (κ.fundamentalMatrix π) := by
  obtain ⟨T, hT⟩ := ENat.ne_top_iff_exists.1
    (hπ.mixingTime_ne_top hκ (one_div_pos.2 (zero_lt_four' ℝ)))
  exact (hasSum_transitionMatrix_pow_sub_stationaryMatrix hπ hT.ge).2

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If `A` is invertible and `A Q_t = Q_t - Q_{t + 1}` for all `t`, then the Cesàro mean
`Σ_{t < n} (1 - t / n) Q_t` is `A⁻¹ (Q_0 - n⁻¹ A⁻¹ (Q_1 - Q_{n + 1}))`. -/
private theorem sum_smul_eq_of_mul_eq_sub {A : Matrix S S ℝ} (hA : IsUnit A.det)
    {Q : ℕ → Matrix S S ℝ} (hstep : ∀ t, A * Q t = Q t - Q (t + 1)) {n : ℕ} (hn : n ≠ 0) :
    ∑ t ∈ range n, (1 - (t : ℝ) / n) • Q t =
      A⁻¹ * (Q 0 - (n : ℝ)⁻¹ • (A⁻¹ * (Q 1 - Q (n + 1)))) := by
  have hsum : ∑ t ∈ range n, Q (t + 1) = A⁻¹ * (Q 1 - Q (n + 1)) := by
    rw [← sum_range_sub' (fun t ↦ Q (t + 1)), ← sum_congr rfl fun t _ ↦ hstep (t + 1), ← mul_sum,
      Matrix.nonsing_inv_mul_cancel_left _ _ hA]
  -- Summation by parts.
  have habel (m : ℕ) : ∑ t ∈ range m, (1 - (t : ℝ) / n) • (Q t - Q (t + 1)) =
      Q 0 - (1 - (m : ℝ) / n) • Q m - (n : ℝ)⁻¹ • ∑ t ∈ range m, Q (t + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, sum_range_succ]
      push_cast
      module
  rw [← hsum, ← sub_zero (Q 0), ← zero_smul ℝ (Q n),
    ← sub_eq_zero.2 (div_self (Nat.cast_ne_zero.2 hn : (n : ℝ) ≠ 0)).symm, ← habel,
    ← sum_congr rfl fun t _ ↦ congrArg _ (hstep t)]
  simp_rw [← Matrix.mul_smul]
  rw [← mul_sum, Matrix.nonsing_inv_mul_cancel_left _ _ hA]

/-- **The fundamental matrix as a Cesàro limit.** For an irreducible chain with stationary
probability `π`, the Cesàro means `Σ_{t < n} (1 - t / n) (P ^ t - Π)` of the partial sums of
`Σ_t (P ^ t - Π)` converge to `Z`. The chain may be periodic. -/
theorem Invariant.tendsto_cesaro_fundamentalMatrix (hπ : κ.Invariant π) :
    Tendsto (fun n : ℕ ↦ ∑ t ∈ range n,
        (1 - (t : ℝ) / n) • (κ.transitionMatrix ^ t - π.stationaryMatrix)) atTop
      (𝓝 (κ.fundamentalMatrix π)) := by
  set A := 1 - κ.transitionMatrix + π.stationaryMatrix with hAdef
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π)
  set Q : ℕ → Matrix S S ℝ := fun t ↦ κ.transitionMatrix ^ t - π.stationaryMatrix
  have hstep (t : ℕ) : A * Q t = Q t - Q (t + 1) := one_sub_transitionMatrix_add_mul_pow_sub hπ t
  -- The matrices `Q t` have entries of absolute value at most `1`.
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • Q (n + 1)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun x ↦ tendsto_pi_nhds.2 fun y ↦ ?_
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Matrix.smul_apply, norm_smul, norm_inv, Real.norm_natCast]
    exact mul_le_of_le_one_right (by positivity)
      ((abs_transitionMatrix_pow_sub_stationaryMatrix_apply_le (n + 1) x y).trans
        tvToStationary_le_one)
  have hlim' : Tendsto (fun n : ℕ ↦ A⁻¹ * (Q 0 - (n : ℝ)⁻¹ • (A⁻¹ * (Q 1 - Q (n + 1))))) atTop
      (𝓝 (A⁻¹ * (Q 0 - A⁻¹ * ((0 : ℝ) • Q 1 - 0)))) := by
    refine Tendsto.const_mul _ (tendsto_const_nhds.sub ?_)
    simp_rw [← Matrix.mul_smul, smul_sub]
    exact (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Q 1)).sub hlim).const_mul _
  have hZ : κ.fundamentalMatrix π = A⁻¹ * (Q 0 - A⁻¹ * ((0 : ℝ) • Q 1 - 0)) := by
    have hPi : A * π.stationaryMatrix = π.stationaryMatrix := by
      rw [hAdef, add_mul, sub_mul, one_mul, transitionMatrix_mul_stationaryMatrix,
        Measure.stationaryMatrix_mul_self, sub_self, zero_add]
    rw [fundamentalMatrix_def, ← hAdef, zero_smul, sub_zero, mul_zero, sub_zero,
      show Q 0 = 1 - π.stationaryMatrix by simp [Q], mul_sub, mul_one, sub_right_inj]
    nth_rw 2 [← hPi]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hA]
  rw [hZ]
  refine hlim'.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (sum_smul_eq_of_mul_eq_sub hA hstep hn).symm

end ProbabilityTheory.Kernel
