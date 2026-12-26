/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.MonteCarlo.RegressionEstimator

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Probability.Distributions.Uniform.Moments

/-!
# The regression estimator for the exponential of a uniform variable

The integral `∫₀¹ eᵘ du = e - 1` is estimated from independent uniform samples `Uᵢ`, with the
sample `Uᵢ` itself as control. The plain average has asymptotic variance
`Var e^U = (e² - 1)/2 - (e - 1)² ≈ 0.2420`. The regression estimator with the estimated coefficient
has `Var e^U - 12 Cov(e^U, U)² = (e² - 1)/2 - (e - 1)² - 3 (3 - e)² ≈ 0.0039`, about sixty times
less.

We also check that for a probability measure `Q` and an integrable control `h` the estimate of
`∫ (a + b h) dQ` is exact, at every finite sample size, as soon as the control takes two values on
the sample.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti

open Probability

/-- **The exponential of a uniform variable, with the variable as control**: the scaled error of
the regression estimator of `e - 1` converges in law to the centered Gaussian of variance
`(e² - 1)/2 - (e - 1)² - 3 (3 - e)²`. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) (hindep : iIndepFun U P) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      ((Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 -
        3 * (3 - Real.exp 1) ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * ((uniformMeasure 0 1).regressionEstimator Real.exp id U n ω - (Real.exp 1 - 1)))
      atTop Y (fun _ ↦ P) P' := by
  have hm {g : ℝ → ℝ} (hg : Continuous g) : MemLp g 2 (uniformMeasure 0 1) := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioc]
    exact hg.memLp_restrict_Ioc 2
  have hvar : (Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 -
      ((3 - Real.exp 1) / 2) ^ 2 / ((1 - 0) ^ 2 / 12) =
        (Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 - 3 * (3 - Real.exp 1) ^ 2 := by
    ring
  rw [← hvar, ← covariance_exp_id_uniformMeasure, ← variance_exp_uniformMeasure,
    ← variance_id_uniformMeasure zero_le_one] at hY
  have h := (uniformMeasure 0 1).tendstoInDistribution_regressionEstimator
    (hm Real.continuous_exp) (hm continuous_id) hU hindep hY
  simpa [integral_uniformMeasure zero_le_one] using h

/-- The asymptotic variance with the control is less than a sixtieth of the variance `Var e^U` of
the plain average. -/
example : 60 * ((Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 - 3 * (3 - Real.exp 1) ^ 2) <
    variance Real.exp (uniformMeasure 0 1) := by
  rw [variance_exp_uniformMeasure]
  nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

/-- **An affine function of the control is integrated exactly**, at every sample size at which the
control `h` takes two different values: the estimate of `∫ (a + b h) dQ` is `a + b ∫ h dQ`, which is
the integral if `Q` is a probability measure and `h` is integrable. -/
example {α Ω : Type*} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q] {h : α → ℝ}
    (hh : Integrable h Q) (a b : ℝ) (X : ℕ → Ω → α) {n : ℕ} {ω : Ω} {i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : h (X i ω) ≠ h (X j ω)) :
    Q.regressionEstimator (fun x ↦ a + b * h x) h X n ω = ∫ x, a + b * h x ∂Q := by
  rw [Q.regressionEstimator_const_add_const_mul a b hi hj hij,
    integral_add (integrable_const a) (hh.const_mul b), integral_const_mul]
  simp

end TauCeti
