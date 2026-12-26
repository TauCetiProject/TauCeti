/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds

/-!
# A Gaussian half-tail comparison at nonpositive quantiles

Write `Φ` for the standard Gaussian distribution function. If `1 - Φ(q) = 2(1 - Φ(p))`
and `q ≤ 0`, then `p² (4 exp(q² - p²) - 1) < log 4`. This is the nonpositive-quantile
part of the scalar comparison used to control the exceptional large radial gap in the
planar Gaussian width–perimeter inequality. The half-tail equation itself forces `p > 0`.

The two cases are separated by the ordering of the squared radii. When `q² ≤ p²`, a
bound on the three-quarter quantile suffices. Otherwise the CDF reflection identity and
the monotonicity of the Mills ratio control the exponential density ratio.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, Lemma 13, Cases 1 and 2.
-/

public section

open ProbabilityTheory Real

namespace TauCeti.Probability

private theorem cdf_two_fifths_lt_two_thirds :
    cdf (gaussianReal 0 1) (2 / 5) < 2 / 3 := by
  have h := cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one
    (r := 2 / 5) (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ, div_eq_mul_inv] at h
  have hc := inv_sqrt_two_mul_pi_lt_d8
  norm_num at hc
  linarith

private theorem millsRatio_two_fifths_lt_one : millsRatio (2 / 5) < 1 := by
  have hΦ := mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half
    (r := 2 / 5) (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ, div_eq_mul_inv] at hΦ
  have hφ : (√(2 * π))⁻¹ * (1 - (2 / 5 : ℝ) ^ 2 / 2) ≤
      gaussianPDFReal 0 1 (2 / 5) := by
    rw [gaussianPDFReal_zero_one]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-((2 / 5 : ℝ) ^ 2 / 2))])
      (by positivity)
  norm_num at hφ
  rw [millsRatio_def, div_lt_one (gaussianPDFReal_pos 0 1 _ one_ne_zero)]
  have hc := inv_sqrt_two_mul_pi_gt_d8
  norm_num at hc
  linarith

private theorem three_quarters_lt_cdf_679_div_1000 :
    3 / 4 < cdf (gaussianReal 0 1) (679 / 1000) := by
  have h := mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half
    (r := 679 / 1000) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ, Nat.factorial, div_eq_mul_inv] at h
  have hc := inv_sqrt_two_mul_pi_gt_d8
  norm_num at hc
  linarith

private theorem sq_mul_four_mul_exp_sub_one_lt_of_sq_le {p q : ℝ}
    (hp : 0 < p) (hq : q ≤ 0)
    (h : 1 - cdf (gaussianReal 0 1) q = 2 * (1 - cdf (gaussianReal 0 1) p))
    (hsq : q ^ 2 ≤ p ^ 2) :
    p ^ 2 * (4 * exp (q ^ 2 - p ^ 2) - 1) < log 4 := by
  have hΦ := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hq
  rw [cdf_gaussianReal_self 0 one_ne_zero] at hΦ
  have hp' : p < 679 / 1000 := by
    apply (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
    linarith [three_quarters_lt_cdf_679_div_1000]
  have he : exp (q ^ 2 - p ^ 2) ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr hsq)
  have hbound : p ^ 2 * (4 * exp (q ^ 2 - p ^ 2) - 1) ≤ 3 * p ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr he)]
  rw [log_four_eq]
  nlinarith [log_two_gt_d9, (sq_lt_sq₀ hp.le (by norm_num)).mpr hp']

private theorem four_mul_sq_mul_exp_lt_of_sq_lt {p q : ℝ}
    (hp : 0 < p) (hq : q ≤ 0)
    (h : 1 - cdf (gaussianReal 0 1) q = 2 * (1 - cdf (gaussianReal 0 1) p))
    (hsq : p ^ 2 < q ^ 2) : 4 * p ^ 2 * exp (q ^ 2 - p ^ 2) < 1 := by
  have hpq : p < -q :=
    (sq_lt_sq₀ hp.le (neg_nonneg.mpr hq)).mp (by simpa using hsq)
  have hΦ := (strictMono_cdf_gaussianReal 0 one_ne_zero) hpq
  rw [cdf_gaussianReal_zero_one_neg] at hΦ
  have hq' : 2 / 5 < -q := by
    apply (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
    rw [cdf_gaussianReal_zero_one_neg]
    linarith [cdf_two_fifths_lt_two_thirds]
  have hR : millsRatio (-q) < 1 :=
    (strictAnti_millsRatio hq').trans millsRatio_two_fifths_lt_one
  have hmass := sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub 0 1
    (a := 0) (b := p) le_rfl hp.le
  rw [cdf_gaussianReal_self 0 one_ne_zero, sub_zero] at hmass
  have hφ : gaussianPDFReal 0 1 p =
      exp ((q ^ 2 - p ^ 2) / 2) * gaussianPDFReal 0 1 q := by
    simp only [gaussianPDFReal_zero_one]
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  have htest : 2 * p * exp ((q ^ 2 - p ^ 2) / 2) ≤ millsRatio (-q) := by
    apply (mul_le_mul_iff_left₀ (gaussianPDFReal_pos 0 1 q one_ne_zero)).mp
    have hRφ := millsRatio_mul_gaussianPDFReal (-q)
    rw [cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_neg] at hRφ
    rw [hφ] at hmass
    nlinarith
  have he : exp ((q ^ 2 - p ^ 2) / 2) ^ 2 = exp (q ^ 2 - p ^ 2) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have hs := (sq_lt_sq₀
    (by positivity : 0 ≤ 2 * p * exp ((q ^ 2 - p ^ 2) / 2)) zero_le_one).mpr (htest.trans_lt hR)
  rw [← he]
  nlinarith

/-- **Gaussian half-tail comparison at a nonpositive quantile.** If the upper Gaussian tail
at `p` is half the upper tail at `q ≤ 0`, then `p² (4 exp(q² - p²) - 1) < log 4`.
No positivity assumption on `p` is needed: the half-tail identity forces it. -/
theorem sq_mul_four_mul_exp_sub_one_lt_log_four_of_half_tail_of_nonpos {p q : ℝ}
    (h : 1 - cdf (gaussianReal 0 1) q = 2 * (1 - cdf (gaussianReal 0 1) p))
    (hq : q ≤ 0) : p ^ 2 * (4 * exp (q ^ 2 - p ^ 2) - 1) < log 4 := by
  have hp : 0 < p := by
    apply (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
    rw [cdf_gaussianReal_self 0 one_ne_zero]
    linarith [cdf_gaussianReal_pos 0 one_ne_zero q]
  rcases le_or_gt (q ^ 2) (p ^ 2) with hsq | hsq
  · exact sq_mul_four_mul_exp_sub_one_lt_of_sq_le hp hq h hsq
  · have hb := four_mul_sq_mul_exp_lt_of_sq_lt hp hq h hsq
    rw [log_four_eq]
    nlinarith [log_two_gt_d9, sq_nonneg p]

end TauCeti.Probability
