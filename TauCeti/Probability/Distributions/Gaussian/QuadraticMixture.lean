/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticMixture
public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.HazardSquare
import TauCeti.Probability.Distributions.Gaussian.TailComparison
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds

/-!
# Gaussian quadratic exponential mixtures

For the standard Gaussian distribution function and its Mills ratio, the mixture
`Φ(y) * exp (-R(y)² * z² / 2) + 1 - Φ(y)` dominates `exp (-z/2)` for `z ≥ 0`,
provided `y ≤ 3/2` or `z ≤ y² + 3/2`. This estimate is used in the comparison of Gaussian
perimeters with strips.

For positive heights up to `3/2`, we use a quadratic remainder bound and estimate
`Φ(y) (1 - Φ(y)) exp (λ(y)²/2)` from below, where `λ = 1/R` is the hazard rate.
This avoids locating the maximum of the exponential difference for each height.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, Lemma 11.
-/

public section

open Real ProbabilityTheory

namespace TauCeti.Probability

private theorem cdf_mul_millsRatio_sq_le (y : ℝ) :
    (cdf (gaussianReal 0 1) y * millsRatio y) ^ 2 ≤ π / 8 := by
  have hp := cdf_gaussianReal_pos 0 one_ne_zero y
  have hφ := gaussianPDFReal_pos 0 1 y one_ne_zero
  have hbound := cdf_gaussianReal_mul_one_sub_cdf_le_exp_div_four y
  rw [← millsRatio_mul_gaussianPDFReal, neg_div,
    exp_neg_sq_div_two_eq_mul_gaussianPDFReal] at hbound
  have hmul : cdf (gaussianReal 0 1) y * millsRatio y ≤ √(2 * π) / 4 := by
    nlinarith
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * π),
    mul_nonneg hp.le (millsRatio_pos y).le]

private theorem exp_neg_half_le_cdf_quadratic_mixture_of_nonpos {y z : ℝ}
    (hy : y ≤ 0) (hz : 0 ≤ z) :
    exp (-z / 2) ≤ cdf (gaussianReal 0 1) y * exp (-millsRatio y ^ 2 * z ^ 2 / 2) +
      (1 - cdf (gaussianReal 0 1) y) := by
  have hp := cdf_gaussianReal_pos 0 one_ne_zero y
  have hp' : cdf (gaussianReal 0 1) y ≤ 1 / 2 := by
    simpa only [cdf_gaussianReal_self 0 one_ne_zero] using
      (monotone_cdf (μ := gaussianReal 0 1) hy)
  have hsq := cdf_mul_millsRatio_sq_le y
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

-- The product of the tail and the hazard exponential is decreasing. Evaluate it at
-- the right endpoint b, replacing the hazard there by a convenient lower bound c ≥ 1.
-- The minimum of exp (h²/2) / h occurs at 1, so c = 1 always works.
private theorem tail_mul_exp_lower {y b c : ℝ} (hy : y ≤ b) (hc : 1 ≤ c)
    (hcb : c = 1 ∨ (4 * c - 3 * b) ^ 2 ≤ b ^ 2 + 8) :
    (√(2 * π))⁻¹ * exp ((c ^ 2 - b ^ 2) / 2) / c ≤
      (1 - cdf (gaussianReal 0 1) y) * exp (gaussianHazard y ^ 2 / 2) := by
  have hc₀ : 0 < c := by linarith
  have hh : gaussianHazard b ≤ c * exp ((gaussianHazard b ^ 2 - c ^ 2) / 2) := by
    have hprod : 0 ≤ (c - 1) * (gaussianHazard b - c) := by
      rcases hcb with rfl | hcb
      · simp
      · have hb := three_mul_add_sqrt_sq_add_eight_div_four_lt_gaussianHazard b
        exact mul_nonneg (by linarith) (by linarith [Real.le_sqrt_of_sq_le hcb])
    have hv := mul_le_mul_of_nonneg_left
      (add_one_le_exp ((gaussianHazard b ^ 2 - c ^ 2) / 2)) hc₀.le
    nlinarith only [hv, mul_nonneg hc₀.le (sq_nonneg (gaussianHazard b - c)),
      mul_nonneg (by linarith : 0 ≤ c + 1) hprod]
  have hT (t : ℝ) := sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero t)
  have he (t : ℝ) : (1 - cdf (gaussianReal 0 1) t) * exp (gaussianHazard t ^ 2 / 2) =
      exp ((gaussianHazard t ^ 2 + 2 * log (1 - cdf (gaussianReal 0 1) t)) / 2) := by
    rw [add_div, mul_div_cancel_left₀ _ two_ne_zero, exp_add, exp_log (hT t), mul_comm]
  refine le_trans (b := (1 - cdf (gaussianReal 0 1) b) * exp (gaussianHazard b ^ 2 / 2)) ?_ ?_
  · rw [div_le_iff₀ hc₀, sub_div, sub_eq_add_neg, exp_add, mul_comm (exp _),
      ← mul_assoc, ← gaussianPDFReal_zero_one, ← gaussianHazard_mul_one_sub_cdf]
    have hm := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (hT b).le (exp_pos (c ^ 2 / 2)).le)
    rw [mul_mul_mul_comm c, ← exp_add, show (gaussianHazard b ^ 2 - c ^ 2) / 2 +
      c ^ 2 / 2 = gaussianHazard b ^ 2 / 2 by ring] at hm
    linarith only [hm]
  · rw [he, he, exp_le_exp]
    exact div_le_div_of_nonneg_right (strictAnti_gaussianHazard_sq_add_two_mul_log.antitone hy)
      (by norm_num)

private theorem mixture_interval {a b c y : ℝ} (ha : 0 ≤ a) (ha₁ : a ^ 2 ≤ 6)
    (hc : 1 ≤ c) (hbc : b ≤ c)
    (hcb : c = 1 ∨ (4 * c - 3 * b) ^ 2 ≤ b ^ 2 + 8)
    (hnum : let t := (c ^ 2 - b ^ 2) / 2
            1 / 3 ≤ (1 / 2 + 0.398 * a * (1 - a ^ 2 / 6)) *
              (0.398 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) / c))
    (hay : a ≤ y) (hyb : y ≤ b) :
    1 / 3 ≤ cdf (gaussianReal 0 1) y * (1 - cdf (gaussianReal 0 1) y) *
      exp (gaussianHazard y ^ 2 / 2) := by
  have hc₀ : 0 < c := by linarith
  have hπ : 0.398 ≤ (√(2 * π))⁻¹ := by linarith [Real.inv_sqrt_two_mul_pi_gt_d8]
  have hp : 1 / 2 + 0.398 * a * (1 - a ^ 2 / 6) ≤ cdf (gaussianReal 0 1) y := by
    have h := mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half ha ha₁ 1
    norm_num [Finset.sum_range_succ, div_eq_mul_inv] at h hπ
    linarith only [h, monotone_cdf (gaussianReal 0 1) hay,
      mul_le_mul_of_nonneg_right hπ (mul_nonneg ha (by linarith : 0 ≤ 1 - a ^ 2 / 6))]
  let t := (c ^ 2 - b ^ 2) / 2
  have ht : 0 ≤ t := by unfold t; nlinarith [ha.trans (hay.trans hyb)]
  have he : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 4
    norm_num [Finset.sum_range_succ] at h
    linarith
  rw [mul_assoc]
  refine hnum.trans (mul_le_mul hp ?_ (by positivity) (cdf_nonneg _ _))
  exact (div_le_div_of_nonneg_right
    (mul_le_mul hπ he (by positivity) (by positivity)) hc₀.le).trans (tail_mul_exp_lower hyb hc hcb)

private theorem mixture_near_zero {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 10) :
    1 / 3 ≤ cdf (gaussianReal 0 1) y * (1 - cdf (gaussianReal 0 1) y) *
      exp (gaussianHazard y ^ 2 / 2) := by
  have hp := monotone_cdf (gaussianReal 0 1) hy
  have hu := cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal 0 1 le_rfl hy
  rw [cdf_gaussianReal_self 0 one_ne_zero] at hp hu
  rw [gaussianPDFReal_zero_one] at hu
  have hπ := Real.inv_sqrt_two_mul_pi_lt_d8
  norm_num at hu hπ
  have hmass : 0.248 ≤ cdf (gaussianReal 0 1) y * (1 - cdf (gaussianReal 0 1) y) := by
    have hu' : cdf (gaussianReal 0 1) y ≤ 0.54 := by
      nlinarith [mul_le_mul_of_nonneg_left hπ.le hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hp)]
  have hh : 0.31 ≤ gaussianHazard y ^ 2 / 2 := by
    have h := pow_le_pow_left₀ (gaussianHazard_pos 0).le (strictMono_gaussianHazard.monotone hy) 2
    rw [gaussianHazard_zero, inv_pow, sq_sqrt (by positivity)] at h
    have : 0.62 ≤ (π / 2)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith [Real.pi_lt_d2]
    linarith
  have he := (quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.31)).trans (exp_le_exp.mpr hh)
  linarith only [mul_le_mul hmass he (by norm_num) (by linarith)]

private theorem mixture_mass_lower {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 3 / 2) :
    1 / 3 ≤ cdf (gaussianReal 0 1) y * (1 - cdf (gaussianReal 0 1) y) *
      exp (gaussianHazard y ^ 2 / 2) := by
  rcases le_total y (1 / 10) with h | h
  · exact mixture_near_zero hy h
  rcases le_total y (3 / 10) with h' | h'
  · refine mixture_interval (c := 1) ?_ ?_ ?_ ?_ ?_ ?_ h h' <;> norm_num
  rcases le_total y (13 / 20) with h | h
  · refine mixture_interval (c := 6 / 5) ?_ ?_ ?_ ?_ ?_ ?_ h' h <;> norm_num
  rcases le_total y 1 with h' | h'
  · refine mixture_interval (c := 3 / 2) ?_ ?_ ?_ ?_ ?_ ?_ h h' <;> norm_num
  · refine mixture_interval (c := 19 / 10) ?_ ?_ ?_ ?_ ?_ ?_ h' hy' <;> norm_num

/-- **Gaussian quadratic mixture comparison** (Latała–Oleszkiewicz, Lemma 11).
For heights up to `3/2` the estimate holds on the whole nonnegative half-line.
At greater heights it holds up to the squared height plus `3/2`. -/
theorem exp_neg_half_le_cdf_quadratic_mixture {y z : ℝ}
    (hyz : y ≤ 3 / 2 ∨ z ≤ y ^ 2 + 3 / 2) (hz : 0 ≤ z) :
    exp (-z / 2) ≤ cdf (gaussianReal 0 1) y * exp (-millsRatio y ^ 2 * z ^ 2 / 2) +
      (1 - cdf (gaussianReal 0 1) y) := by
  rcases le_total y 0 with hy | hy
  · exact exp_neg_half_le_cdf_quadratic_mixture_of_nonpos hy hz
  rcases le_or_gt y (3 / 2) with h | h
  · have hr : 5 * (cdf (gaussianReal 0 1) y * (gaussianHazard y)⁻¹) ^ 2 ≤ 2 := by
      rw [inv_gaussianHazard]
      linarith [cdf_mul_millsRatio_sq_le y, Real.pi_lt_d2]
    simpa only [inv_gaussianHazard] using
      exp_neg_half_le_quadratic_mixture_of_mul_exp_ge hr (mixture_mass_lower hy h) hz
  have hsmall : z ≤ gaussianHazard y ^ 2 := by
    linarith [hyz.resolve_left h.not_ge, three_halves_lt_gaussianHazard_sq_sub_sq h.le]
  apply exp_neg_half_le_quadratic_mixture_of_mul_le_one (cdf_le_one _ _) hz
  rw [← inv_gaussianHazard, inv_pow, inv_mul_eq_div, div_le_one (pow_pos (gaussianHazard_pos y) 2)]
  exact hsmall

end TauCeti.Probability
