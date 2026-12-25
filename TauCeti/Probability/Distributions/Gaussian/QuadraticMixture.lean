/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticMixture
public import TauCeti.Probability.Distributions.Gaussian.MillsRatio

/-!
# Gaussian quadratic exponential mixtures

At a nonpositive argument of the standard Gaussian distribution function, the mixture
`Φ(y) * exp (-R(y)² * z² / 2) + 1 - Φ(y)` dominates `exp (-z/2)` for `z ≥ 0`,
where `R` is the Mills ratio. This estimate is used in the comparison of Gaussian
perimeters with strips.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, the nonpositive-argument case of Lemma 11.
-/

public section

open Real ProbabilityTheory

namespace TauCeti.Probability

/-- **Gaussian quadratic mixture at a nonpositive argument.** With `Φ` the standard normal
distribution function and `R` its Mills ratio, `Φ(y) exp (-R(y)² z²/2) + 1 - Φ(y)` dominates
`exp (-z/2)` for `y ≤ 0` and `z ≥ 0`. -/
theorem exp_neg_half_le_cdf_quadratic_mixture {y z : ℝ} (hy : y ≤ 0) (hz : 0 ≤ z) :
    exp (-z / 2) ≤ cdf (gaussianReal 0 1) y * exp (-millsRatio y ^ 2 * z ^ 2 / 2) +
      (1 - cdf (gaussianReal 0 1) y) := by
  have hp := cdf_gaussianReal_pos 0 one_ne_zero y
  have hp' : cdf (gaussianReal 0 1) y ≤ 1 / 2 := by
    simpa only [cdf_gaussianReal_self 0 one_ne_zero] using
      (monotone_cdf (μ := gaussianReal 0 1) hy)
  have hφ := gaussianPDFReal_pos 0 1 y one_ne_zero
  have hbound := cdf_gaussianReal_mul_one_sub_cdf_le_exp_div_four y
  rw [← millsRatio_mul_gaussianPDFReal, neg_div,
    exp_neg_sq_div_two_eq_mul_gaussianPDFReal] at hbound
  have hmul : cdf (gaussianReal 0 1) y * millsRatio y ≤ √(2 * π) / 4 := by
    nlinarith
  have hsq : (cdf (gaussianReal 0 1) y * millsRatio y) ^ 2 ≤ π / 8 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * π),
      mul_nonneg hp.le (millsRatio_pos y).le]
  have hcoef : millsRatio y ^ 2 / 2 ≤ π / (16 * cdf (gaussianReal 0 1) y ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hsq]
  calc
    exp (-z / 2) ≤ cdf (gaussianReal 0 1) y *
        exp (-π * z ^ 2 / (16 * cdf (gaussianReal 0 1) y ^ 2)) +
          (1 - cdf (gaussianReal 0 1) y) := exp_neg_half_le_quadratic_mixture hp.le hp' hz
    _ ≤ _ := by
      refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp.le) le_rfl
      calc
        -π * z ^ 2 / (16 * cdf (gaussianReal 0 1) y ^ 2) =
            -(π / (16 * cdf (gaussianReal 0 1) y ^ 2) * z ^ 2) := by ring
        _ ≤ -(millsRatio y ^ 2 / 2 * z ^ 2) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hcoef (sq_nonneg z))
        _ = -millsRatio y ^ 2 * z ^ 2 / 2 := by ring

end TauCeti.Probability
