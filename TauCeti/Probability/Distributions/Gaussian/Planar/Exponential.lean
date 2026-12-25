/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# An exponential mixture estimate for Gaussian perimeter comparisons

For `0 < p ≤ 1/2` and `z ≥ 0`, a mixture of a constant and a Gaussian exponential
bounds `exp (-z/2)` from above:
`exp (-z / 2) ≤ p * exp (-π * z ^ 2 / (16 * p ^ 2)) + (1 - p)`.
This scalar estimate is used in the comparison of the
Gaussian perimeters of planar convex hypographs with those of symmetric strips.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, Lemmas 9–10.
-/

open Real

namespace TauCeti.Probability

/-- The denominator of the cutoff `8 * p / (π + 2 * (p - 1) * p)` is positive. -/
private theorem pi_add_two_mul_sub_one_mul_pos (p : ℝ) : 0 < π + 2 * (p - 1) * p := by
  nlinarith [pi_gt_three, sq_nonneg (p - 1 / 2)]

private theorem one_le_one_sub_mul_exp_planar {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 1 / 2) :
    1 ≤ (1 - p) * exp (4 * p / (π + 2 * (p - 1) * p)) := by
  have hD := pi_add_two_mul_sub_one_mul_pos p
  have hp₁ : 0 < 1 - p := by linarith
  -- After clearing denominators, the quadratic remainder bound for `-log (1 - p)` suffices.
  have hpoly : (2 - p) * (π + 2 * (p - 1) * p) ≤ 8 * (1 - p) := by
    nlinarith [mul_le_mul_of_nonneg_left pi_lt_d2.le (by linarith : 0 ≤ 2 - p),
      mul_nonneg hp.le (sub_nonneg.2 hp₂), mul_nonneg (sq_nonneg p) (sub_nonneg.2 hp₂)]
  have hfrac : p + p ^ 2 / (2 * (1 - p)) ≤ 4 * p / (π + 2 * (p - 1) * p) := by
    calc
      p + p ^ 2 / (2 * (1 - p)) = p * (2 - p) / (2 * (1 - p)) := by field_simp; ring
      _ ≤ 4 * p / (π + 2 * (p - 1) * p) := by
        rw [div_le_div_iff₀ (by positivity) hD]
        nlinarith [mul_le_mul_of_nonneg_left hpoly hp.le]
  have hexp := (neg_log_one_sub_le_iff (by linarith)).1 <|
    (sub_le_iff_le_add'.1 (neg_log_one_sub_sub_le hp.le (by linarith))).trans hfrac
  rw [exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ (exp_pos _)] at hexp
  exact hexp

/-- The exponential-mixture estimate of Latała–Oleszkiewicz, Lemma 10:
for `0 < p ≤ 1/2` and `0 ≤ z`,
`exp (-z / 2) ≤ p * exp (-π * z ^ 2 / (16 * p ^ 2)) + (1 - p)`.
This scalar estimate is used in Gaussian perimeter comparison. -/
public theorem exp_neg_div_two_le_mul_exp_neg_sq_add {p z : ℝ} (hp : 0 < p) (hp₂ : p ≤ 1 / 2)
    (hz : 0 ≤ z) : exp (-z / 2) ≤ p * exp (-π * z ^ 2 / (16 * p ^ 2)) + (1 - p) := by
  have hD := pi_add_two_mul_sub_one_mul_pos p
  suffices h : 1 ≤ p * exp (z / 2 - π * z ^ 2 / (16 * p ^ 2)) +
      (1 - p) * exp (z / 2) by
    have e₁ : exp (-z / 2) * exp (z / 2 - π * z ^ 2 / (16 * p ^ 2)) =
        exp (-π * z ^ 2 / (16 * p ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have e₂ : exp (-z / 2) * exp (z / 2) = 1 := by
      rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
    calc
      exp (-z / 2) = exp (-z / 2) * 1 := (mul_one _).symm
      _ ≤ exp (-z / 2) * (p * exp (z / 2 - π * z ^ 2 / (16 * p ^ 2)) +
          (1 - p) * exp (z / 2)) := by gcongr
      _ = p * exp (-π * z ^ 2 / (16 * p ^ 2)) + (1 - p) := by
        linear_combination p * e₁ + (1 - p) * e₂
  by_cases hsmall : z ≤ 8 * p / (π + 2 * (p - 1) * p)
  -- Near zero, the linear and quadratic Taylor lower bounds suffice.
  · have hlin := add_one_le_exp (z / 2 - π * z ^ 2 / (16 * p ^ 2))
    have hquad := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ z / 2)
    have hbound : (π + 2 * (p - 1) * p) * z ≤ 8 * p := by
      rwa [le_div_iff₀ hD, mul_comm] at hsmall
    have hpoly : 1 ≤ p * (1 + z / 2 - π * z ^ 2 / (16 * p ^ 2)) +
        (1 - p) * (1 + z / 2 + (z / 2) ^ 2 / 2) := by
      field_simp
      nlinarith [mul_nonneg hz (sub_nonneg.2 hbound)]
    nlinarith [mul_le_mul_of_nonneg_left hlin hp.le,
      mul_le_mul_of_nonneg_left hquad (by linarith : 0 ≤ 1 - p)]
  -- Beyond the Taylor range, the constant part of the mixture suffices.
  · have hlarge : 4 * p / (π + 2 * (p - 1) * p) ≤ z / 2 := by
      have hn := (not_le.1 hsmall).le
      rw [div_le_iff₀ hD]
      rw [div_le_iff₀ hD] at hn
      linarith
    have := (one_le_one_sub_mul_exp_planar hp hp₂).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 hlarge) (by linarith : 0 ≤ 1 - p))
    linarith [mul_nonneg hp.le (exp_pos (z / 2 - π * z ^ 2 / (16 * p ^ 2))).le]

end TauCeti.Probability
