/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Analysis.SpecialFunctions.Exp.MixtureMaximum

/-!
# Interval certificates for the planar Gaussian exponential comparison

Write `Φ` for the standard Gaussian distribution function and `R` for its Mills ratio.
Two derivative tests at one nonnegative profile height `a`, together with a bound by the
Gaussian tail at `b`, imply

`exp (-t/2) ≤ Φ(y) exp (-R(y)² t²/2) + 1-Φ(y)`

for every `a ≤ y ≤ b` and `t ≥ 0`. The cited argument covers `0 ≤ y ≤ 1.5` by finitely many
such certificates. The comparison for all `t ≥ 0` fails for every sufficiently large `y`, so no
certificate exists there; above `y = 1.5` the source only claims it for `0 ≤ t ≤ y² + 1.5`.
The tests are explicit scalar exponential inequalities; no global mixture estimate is assumed.

For `R(y)² t ≤ 1` the comparison is immediate. Otherwise the Mills ratio decreases with `y`,
and the maximum-bracketing estimate applies at the left endpoint `a` on its entire remaining
half-line. This is the interval propagation argument behind the numerical table in the source.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Lemma 11.
-/

public section

open Real ProbabilityTheory

namespace TauCeti.Probability

/-- **An interval certificate for the Gaussian quadratic mixture comparison.** Derivative
tests at `z,Z` for the left profile endpoint `a ≥ 0`, and a rectangular bound by the tail at
`b`, certify the comparison for all heights between `a` and `b` and all `t ≥ 0`. -/
theorem exp_neg_div_two_le_cdf_gaussianReal_mul_exp_neg_millsRatio_sq_add_one_sub_cdf_of_bounds
    {a b z Z : ℝ}
    (ha : 0 ≤ a) (hzZ : z < Z)
    (hdz : exp (-z / 2) / 2 ≤ cdf (gaussianReal 0 1) a * millsRatio a ^ 2 * z *
      exp (-millsRatio a ^ 2 * z ^ 2 / 2))
    (hdZ : cdf (gaussianReal 0 1) a * millsRatio a ^ 2 * Z *
      exp (-millsRatio a ^ 2 * Z ^ 2 / 2) ≤ exp (-Z / 2) / 2)
    (hbound : exp (-z / 2) - cdf (gaussianReal 0 1) a *
      exp (-millsRatio a ^ 2 * Z ^ 2 / 2) ≤ 1 - cdf (gaussianReal 0 1) b)
    {y t : ℝ} (hay : a ≤ y) (hyb : y ≤ b) (ht : 0 ≤ t) :
    exp (-t / 2) ≤ cdf (gaussianReal 0 1) y *
      exp (-millsRatio y ^ 2 * t ^ 2 / 2) + 1 - cdf (gaussianReal 0 1) y := by
  have hma := millsRatio_pos a
  have hmy := millsRatio_pos y
  have hpa0 := cdf_gaussianReal_pos 0 one_ne_zero a
  have hz : 0 < z := (mul_pos_iff_of_pos_left (by positivity)).1 <|
    (mul_pos_iff_of_pos_right (exp_pos _)).1 ((half_pos (exp_pos _)).trans_le hdz)
  have hpy := (cdf_gaussianReal_pos 0 one_ne_zero y).le
  have hpy1 := (cdf_gaussianReal_lt_one 0 one_ne_zero y).le
  by_cases hsmall : millsRatio y ^ 2 * t ≤ 1
  · have he : exp (-t / 2) ≤ exp (-millsRatio y ^ 2 * t ^ 2 / 2) := by
      apply exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_right hsmall ht]
    have he1 : exp (-t / 2) ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith [mul_nonneg hpy (sub_nonneg.mpr he),
      mul_nonneg (sub_nonneg.mpr hpy1) (sub_nonneg.mpr he1)]
  · have hm : millsRatio y ≤ millsRatio a := strictAnti_millsRatio.antitone hay
    have ht' : (millsRatio a ^ 2)⁻¹ ≤ t := by
      calc
        _ ≤ (millsRatio y ^ 2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).2
          (pow_le_pow_left₀ hmy.le hm 2)
        _ ≤ t := (inv_le_iff_one_le_mul₀' (by positivity)).2 (lt_of_not_ge hsmall).le
    have hpa : 1 / 2 ≤ cdf (gaussianReal 0 1) a := by
      rw [← cdf_gaussianReal_self 0 one_ne_zero]
      exact monotone_cdf (gaussianReal 0 1) ha
    have hgap := exp_neg_div_two_sub_mul_exp_neg_mul_sq_div_two_le_of_bounds
      hpa hz hzZ hdz hdZ ht'
    have hprod : cdf (gaussianReal 0 1) a * exp (-millsRatio a ^ 2 * t ^ 2 / 2) ≤
        cdf (gaussianReal 0 1) y * exp (-millsRatio y ^ 2 * t ^ 2 / 2) := by
      refine mul_le_mul (monotone_cdf (gaussianReal 0 1) hay) ?_ (exp_pos _).le hpy
      apply exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmy.le hm 2) (sq_nonneg t)]
    have htail := monotone_cdf (μ := gaussianReal 0 1) hyb
    linarith

end TauCeti.Probability
