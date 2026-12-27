/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.Distributions.BiasedBinary

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Fin.EndpointAverage
import TauCeti.Analysis.SpecificLimits.MaxOneSubPow
import TauCeti.Probability.BrownianMotion.QuadraticVariation.PartialIncrement
import TauCeti.Probability.Cdf

/-!
# Temporal midpoints for Brownian motion with a biased clock

Let `A` be the distribution function of the biased binary law with zero-digit probability `p`, for
`0 < p < 1`, and let `M s = B (A s)` be a Brownian motion run with the clock `A`. If `B` has
continuous paths, then `M` is a continuous martingale with the deterministic quadratic variation
`A`.

In every dyadic interval the clock spends the fraction `p` of its increase on the left half. So on
the dyadic grids of `[0, 1]` the sums `∑ (M(midⱼ) - M(leftⱼ)) * (M(rightⱼ) - M(leftⱼ))` converge to
`p` in mean square. The temporal-midpoint sums `∑ M(midⱼ) * (M(rightⱼ) - M(leftⱼ))` then converge
to `(M 1 ^ 2 - M 0 ^ 2) / 2 + (p - 1 / 2)`, while the symmetric-endpoint sums are equal to
`(M 1 ^ 2 - M 0 ^ 2) / 2`. For `p ≠ 1 / 2` the two limits differ. So in the Stratonovich integral
of a general continuous martingale the endpoint average cannot be replaced by the value at the
temporal midpoint, as it can for Brownian motion
(`ProbabilityTheory.IsBrownianReal.tendstoInMeasure_stratonovich_midpoint_sum`).

## Main results

For `M = B ∘ clock p` on the dyadic grid of level `n` of `[0, 1]`:

* `ProbabilityTheory.IsPreBrownianReal.integral_sum_sub_biasedClock`: for `p < 1` the sum
  `∑ (M(midⱼ) - M(leftⱼ)) * (M(rightⱼ) - M(leftⱼ))` has mean `p`.
* `ProbabilityTheory.IsPreBrownianReal.variance_sum_sub_biasedClock_le`: its variance is at most
  `2 * p * max p (1 - p) ^ n`.
* `ProbabilityTheory.IsPreBrownianReal.tendsto_integral_sq_sum_sub_biasedClock`: for `0 < p < 1` it
  tends to `p` in mean square.
* `ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_midpoint_sum_biasedClock`: the limit of the
  temporal-midpoint sums for `0 < p < 1`.
* `TauCeti.Examples.BiasedClock.symmetric_sum_eq`: the value of the symmetric-endpoint sums.
* `ProbabilityTheory.IsPreBrownianReal.not_tendstoInMeasure_midpoint_sum_biasedClock`: for
  `0 < p < 1` and `p ≠ 1 / 2` the temporal-midpoint sums do not tend to this value.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter V, §5.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology unitInterval

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {p : I}

namespace TauCeti.Examples.BiasedClock

/-- The clock: the distribution function of the biased binary law. -/
noncomputable def clock (p : I) (s : ℝ) : ℝ≥0 :=
  (cdf (biasedBinary p) s).toNNReal

/-- The clock is the distribution function of the biased binary law, as a real number. -/
@[simp]
theorem coe_clock (p : I) (s : ℝ) : (clock p s : ℝ) = cdf (biasedBinary p) s :=
  Real.coe_toNNReal _ (cdf_nonneg _ _)

/-- The clock is nondecreasing. -/
theorem monotone_clock (p : I) : Monotone (clock p) :=
  fun _ _ h ↦ Real.toNNReal_mono (monotone_cdf _ h)

/-- For `0 < p < 1` the clock is continuous. -/
theorem continuous_clock (h0 : 0 < p) (h1 : p < 1) : Continuous (clock p) := by
  have := nullSingletonClass_biasedBinary h0 h1
  exact continuous_real_toNNReal.comp (Measure.continuous_cdf_of_noAtoms _)

/-- For `p < 1` the clock starts at `0`. -/
@[simp]
theorem clock_zero (h1 : p < 1) : clock p 0 = 0 := by
  rw [clock, cdf_biasedBinary_zero h1, Real.toNNReal_zero]

/-- The clock reaches `1` at time `1`. -/
@[simp]
theorem clock_one (p : I) : clock p 1 = 1 := by
  rw [clock, cdf_biasedBinary_of_one_le le_rfl, Real.toNNReal_one]

/-! ### The dyadic grids, seen through the clock -/

/-- The clock at the points `j / 2 ^ n`. -/
private noncomputable def grid (p : I) (n : ℕ) (j : Fin (2 ^ n + 1)) : ℝ≥0 :=
  clock p (j / 2 ^ n)

/-- The clock at the midpoints of the intervals `[j / 2 ^ n, (j + 1) / 2 ^ n]`. -/
private noncomputable def mid (p : I) (n : ℕ) (j : Fin (2 ^ n)) : ℝ≥0 :=
  clock p ((j + 1 / 2) / 2 ^ n)

/-- The clock at a midpoint is at least the clock at the left end. -/
private theorem grid_castSucc_le_mid (p : I) (n : ℕ) (j : Fin (2 ^ n)) :
    grid p n j.castSucc ≤ mid p n j :=
  monotone_clock p (by rw [Fin.val_castSucc]; gcongr; linarith)

/-- The clock at a midpoint is at most the clock at the right end. -/
private theorem mid_le_grid_succ (p : I) (n : ℕ) (j : Fin (2 ^ n)) :
    mid p n j ≤ grid p n j.succ :=
  monotone_clock p (by rw [Fin.val_succ, Nat.cast_add_one]; gcongr; norm_num)

/-- The first grid point. -/
private theorem grid_zero (p : I) (n : ℕ) : grid p n 0 = clock p 0 := by
  simp [grid]

/-- The last grid point. -/
private theorem grid_last (p : I) (n : ℕ) : grid p n (Fin.last (2 ^ n)) = clock p 1 := by
  simp [grid]

/-- The mesh of the grid at level `n`. -/
private theorem grid_succ_sub_le (p : I) (n : ℕ) (j : Fin (2 ^ n)) :
    (grid p n j.succ : ℝ) - grid p n j.castSucc ≤ max (p : ℝ) (1 - p) ^ n := by
  simpa [grid] using cdf_biasedBinary_sub_le p n j

/-- The increases of the clock over the left halves of the dyadic intervals of length `2⁻ⁿ` add up
to the fraction `p` of its increase over `[0, 1]`. -/
private theorem sum_mid_sub_grid (p : I) (n : ℕ) :
    ∑ j, ((mid p n j : ℝ) - grid p n j.castSucc) = p * (1 - clock p 0) := by
  have h (j : Fin (2 ^ n)) : (mid p n j : ℝ) - grid p n j.castSucc =
      p * (grid p n j.succ - grid p n j.castSucc) := by
    simpa [mid, grid] using cdf_biasedBinary_midpoint_sub p n j
  simp only [h, ← Finset.mul_sum]
  rw [Fin.sum_univ_succ_sub_castSucc (fun j ↦ (grid p n j : ℝ)), grid_last, grid_zero, clock_one,
    NNReal.coe_one]

/-- For `p < 1` the clock starts at `0`, so the increases over the left halves add up to `p`. -/
private theorem sum_mid_sub_grid_of_lt_one (h1 : p < 1) (n : ℕ) :
    ∑ j, ((mid p n j : ℝ) - grid p n j.castSucc) = p := by
  rw [sum_mid_sub_grid, clock_zero h1, NNReal.coe_zero, sub_zero, mul_one]

/-! ### The sums of the time-changed Brownian motion -/

/-- The symmetric-endpoint sums of `M = B ∘ clock p` against itself over the dyadic grids of
`[0, 1]` are equal to `(M 1 ^ 2 - M 0 ^ 2) / 2`. -/
theorem symmetric_sum_eq (B : ℝ≥0 → Ω → ℝ) (p : I) (n : ℕ) (ω : Ω) :
    ∑ j : Fin (2 ^ n), (B (clock p (j / 2 ^ n)) ω + B (clock p ((j + 1) / 2 ^ n)) ω) / 2 *
        (B (clock p ((j + 1) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω) =
      (B (clock p 1) ω ^ 2 - B (clock p 0) ω ^ 2) / 2 := by
  simpa [grid] using Fin.sum_univ_add_div_two_mul_sub (fun j ↦ B (grid p n j) ω)

end TauCeti.Examples.BiasedClock

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti TauCeti.Examples.BiasedClock

/-- For `p < 1`, the sum over the dyadic intervals of length `2⁻ⁿ` of the increment of
`M = B ∘ clock p` over the left half times its increment over the interval has mean `p`. -/
theorem integral_sum_sub_biasedClock (hB : IsPreBrownianReal B P) (h1 : p < 1) (n : ℕ) :
    ∫ ω, ∑ j : Fin (2 ^ n), (B (clock p ((j + 1 / 2) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω) *
      (B (clock p ((j + 1) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω) ∂P = p := by
  simpa [grid, mid] using (hB.integral_sum_sub_mul_sub (grid_castSucc_le_mid p n)
    (mid_le_grid_succ p n)).trans (sum_mid_sub_grid_of_lt_one h1 n)

/-- The sum over the dyadic intervals of length `2⁻ⁿ` of the increment of `M = B ∘ clock p` over the
left half times its increment over the interval has variance at most `2 * p * max p (1 - p) ^ n`. -/
theorem variance_sum_sub_biasedClock_le (hB : IsPreBrownianReal B P) (n : ℕ) :
    Var[fun ω ↦ ∑ j : Fin (2 ^ n),
      (B (clock p ((j + 1 / 2) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω) *
        (B (clock p ((j + 1) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω); P] ≤
      2 * p * max (p : ℝ) (1 - p) ^ n := by
  have hp := unitInterval.nonneg p
  have h := hB.variance_sum_sub_mul_sub_le (grid_castSucc_le_mid p n) (mid_le_grid_succ p n)
    (grid_succ_sub_le p n)
  rw [sum_mid_sub_grid] at h
  have hle : (p : ℝ) * (1 - clock p 0) ≤ p :=
    mul_le_of_le_one_right hp (sub_le_self _ (NNReal.coe_nonneg _))
  refine le_trans ?_ (h.trans (by gcongr))
  simp [grid, mid]

/-- For `0 < p < 1`, the sums over the dyadic intervals of length `2⁻ⁿ` of the increment of
`M = B ∘ clock p` over the left half times its increment over the interval tend to `p` in mean
square. -/
theorem tendsto_integral_sq_sum_sub_biasedClock (hB : IsPreBrownianReal B P) (h0 : 0 < p)
    (h1 : p < 1) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (∑ j : Fin (2 ^ n),
      (B (clock p ((j + 1 / 2) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω) *
        (B (clock p ((j + 1) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω) - p) ^ 2 ∂P) atTop (𝓝 0) := by
  simpa [grid, mid] using hB.tendsto_integral_sq_sum_sub_mul_sub_sub (grid_castSucc_le_mid p)
    (mid_le_grid_succ p) (grid_succ_sub_le p) (tendsto_max_one_sub_pow (K := ℝ) h0 h1)
    (tendsto_const_nhds.congr fun n ↦ (sum_mid_sub_grid_of_lt_one h1 n).symm)

/-- For `0 < p < 1`, the temporal-midpoint sums of `M = B ∘ clock p` against itself over the dyadic
grids of `[0, 1]` tend in probability to `(M 1 ^ 2 - M 0 ^ 2) / 2 + (p - 1 / 2)`. -/
theorem tendstoInMeasure_midpoint_sum_biasedClock (hB : IsPreBrownianReal B P) (h0 : 0 < p)
    (h1 : p < 1) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ ∑ j : Fin (2 ^ n), B (clock p ((j + 1 / 2) / 2 ^ n)) ω *
        (B (clock p ((j + 1) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω)) atTop
      (fun ω ↦ (B (clock p 1) ω ^ 2 - B (clock p 0) ω ^ 2) / 2 + (p - 1 / 2)) := by
  simpa [grid, mid, h1] using hB.tendstoInMeasure_sum_mul_sub
    (grid_castSucc_le_mid p) (mid_le_grid_succ p) (grid_zero p) (grid_last p) (grid_succ_sub_le p)
    (tendsto_max_one_sub_pow (K := ℝ) h0 h1)
    (tendsto_const_nhds.congr fun n ↦ (sum_mid_sub_grid_of_lt_one h1 n).symm)

/-- For `0 < p < 1` with `p ≠ 1 / 2`, the temporal-midpoint sums of `M = B ∘ clock p` against itself
do not tend in probability to the value `(M 1 ^ 2 - M 0 ^ 2) / 2` of the symmetric-endpoint sums. -/
theorem not_tendstoInMeasure_midpoint_sum_biasedClock (hB : IsPreBrownianReal B P) (h0 : 0 < p)
    (h1 : p < 1) (hp : (p : ℝ) ≠ 1 / 2) :
    ¬ TendstoInMeasure P (fun (n : ℕ) ω ↦ ∑ j : Fin (2 ^ n), B (clock p ((j + 1 / 2) / 2 ^ n)) ω *
        (B (clock p ((j + 1) / 2 ^ n)) ω - B (clock p (j / 2 ^ n)) ω)) atTop
      (fun ω ↦ (B (clock p 1) ω ^ 2 - B (clock p 0) ω ^ 2) / 2) := by
  intro h
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω, hω⟩ :=
    (tendstoInMeasure_ae_unique (hB.tendstoInMeasure_midpoint_sum_biasedClock h0 h1) h).exists
  exact hp (sub_eq_zero.1 (by simpa using hω))

end ProbabilityTheory.IsPreBrownianReal
