/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Bivariate.Plackett
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Checks for the bivariate normal distribution function

At the origin, `TauCeti.Probability.bivariateNormalCdf_zero_zero` gives Sheppard's
arcsine formula for `|ρ| ≤ 1`. Differentiating it checks Plackett's identity for `|ρ| < 1`.
The quadrant probabilities at `ρ = -1` and `ρ = 1` are `0` and `1/2`. At `ρ = 1` there
is a jump from the right because Mathlib uses the point mass at the mean for an
invalid covariance matrix.

With second threshold zero, independence halves the first marginal probability.
At correlation `-1`, a first threshold of `-1` instead gives an empty interval.

## References

* W. F. Sheppard, *On the calculation of the double integral expressing normal correlation*,
  Trans. Cambridge Philos. Soc. **19** (1900), 23–66, for the quadrant formula.
* R. L. Plackett, *A reduction formula for normal multivariate integrals*,
  Biometrika **41** (1954), 351–360, for the correlation derivative.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.Bivariate

/-- For `|ρ| < 1`, Sheppard's formula gives the correlation derivative at zero thresholds. -/
theorem hasDerivAt_bivariateNormalCdf_zero_zero {ρ : ℝ} (hρ : |ρ| < 1) :
    HasDerivAt (fun r ↦ bivariateNormalCdf r 0 0) (1 / (2 * π * √(1 - ρ ^ 2))) ρ := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hρ
  have hd := ((hasDerivAt_arcsin hl.ne' hu.ne).div_const (2 * π)).const_add (1 / 4)
  rw [div_div, mul_comm (√_)] at hd
  have he : (fun r ↦ bivariateNormalCdf r 0 0) =ᶠ[𝓝 ρ]
      (fun r ↦ 1 / 4 + arcsin r / (2 * π)) := by
    filter_upwards [Ioo_mem_nhds hl hu] with r hr
    exact bivariateNormalCdf_zero_zero (abs_lt.mpr hr).le
  exact hd.congr_of_eventuallyEq he

/-- At the origin the density formula reduces to the reciprocal of the normalizing
factor. Both sides vanish for `1 ≤ |ρ|`. -/
example (ρ : ℝ) : bivariateNormalPDFReal ρ 0 0 = 1 / (2 * π * √(1 - ρ ^ 2)) := by
  simp [bivariateNormalPDFReal_def]

/-- For `|ρ| < 1`, Plackett's derivative at the origin agrees with the value obtained
by differentiating Sheppard's formula. -/
example {ρ : ℝ} (hρ : |ρ| < 1) :
    HasDerivAt (fun r ↦ bivariateNormalCdf r 0 0) (bivariateNormalPDFReal ρ 0 0) ρ ∧
      bivariateNormalPDFReal ρ 0 0 = 1 / (2 * π * √(1 - ρ ^ 2)) := by
  have hd := hasDerivAt_bivariateNormalCdf hρ 0 0
  exact ⟨hd, hd.unique (hasDerivAt_bivariateNormalCdf_zero_zero hρ)⟩

/-- At perfect positive correlation the quadrant has probability one half. -/
example : bivariateNormalCdf 1 0 0 = 1 / 2 := by simp

/-- For `1 < |r|` the covariance is invalid and the CDF at zero thresholds equals one. -/
theorem bivariateNormalCdf_zero_zero_of_one_lt_abs {r : ℝ} (hr : 1 < |r|) :
    bivariateNormalCdf r 0 0 = 1 := by
  have hC : ¬ (corrMatrix2 r).PosSemidef := mt posSemidef_corrMatrix2_iff.mp hr.not_ge
  rw [bivariateNormalCdf_def, multivariateGaussian_of_not_posSemidef _ hC,
    Measure.dirac_real_apply_of_mem (by simp)]

/-- At zero thresholds the jump from the right at `ρ = 1` rules out differentiability. -/
theorem not_differentiableAt_bivariateNormalCdf_one :
    ¬ DifferentiableAt ℝ (fun r ↦ bivariateNormalCdf r 0 0) 1 := by
  intro hd
  have he : (fun r ↦ bivariateNormalCdf r 0 0) =ᶠ[𝓝[>] 1] fun _ ↦ 1 :=
    eventually_mem_nhdsWithin.mono fun r hr ↦
      bivariateNormalCdf_zero_zero_of_one_lt_abs (lt_of_lt_of_le hr (le_abs_self r))
  have h := tendsto_nhds_unique_of_eventuallyEq
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds he
  norm_num at h

/-- At perfect negative correlation the quadrant has probability zero. -/
example : bivariateNormalCdf (-1) 0 0 = 0 := by norm_num

/-- Independence halves the first marginal probability when the second threshold is zero. -/
example (h : ℝ) : bivariateNormalCdf 0 h 0 = cdf (gaussianReal 0 1) h / 2 := by
  simp [div_eq_mul_inv]

/-- At thresholds `-1` and `0` the difference in the lower Fréchet bound is negative. -/
private theorem cdf_gaussianReal_neg_one_add_cdf_zero_sub_one_lt_zero :
    cdf (gaussianReal 0 1) (-1) + cdf (gaussianReal 0 1) 0 - 1 < 0 := by
  linarith [strictMono_cdf_gaussianReal 0 one_ne_zero (neg_one_lt_zero : (-1 : ℝ) < 0),
    cdf_gaussianReal_self 0 one_ne_zero]

/-- At correlation `-1` and thresholds `-1` and `0`, the lower Fréchet bound truncates to zero. -/
example : bivariateNormalCdf (-1) (-1) 0 = 0 := by
  rw [bivariateNormalCdf_neg_one,
    max_eq_right cdf_gaussianReal_neg_one_add_cdf_zero_sub_one_lt_zero.le]

/-- The corresponding interval for the first coordinate is empty and has probability zero. -/
example : (gaussianReal 0 1).real (Icc 0 (-1)) = 0 := by norm_num

end TauCeti.Examples.Bivariate
