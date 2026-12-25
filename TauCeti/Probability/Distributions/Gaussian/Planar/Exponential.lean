/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Chord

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

/-- An exponential lying below the line `1 - s` at a right endpoint `a > 0` stays below it on
`[0, a]`, by convexity. -/
private theorem exp_neg_mul_le_one_sub_of_le {a c p : ℝ} (ha : 0 < a)
    (hend : exp (-(c * a)) ≤ 1 - a) (hp : 0 ≤ p) (hpa : p ≤ a) :
    exp (-(c * p)) ≤ 1 - p := by
  have hc := exp_mul_le_add_mul ha ⟨hp, hpa⟩ (-c)
  simp only [mul_zero, exp_zero, zero_mul, sub_zero, neg_mul, mul_one, div_self ha.ne'] at hc
  have hslope : (exp (-(c * a)) - 1) / a * p ≤ -p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left hend hp]
  linarith

private theorem one_le_one_sub_mul_exp_planar {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 1 / 2) :
    1 ≤ (1 - p) * exp (4 * p / (π + 2 * (p - 1) * p)) := by
  have hD : 0 < π + 2 * (p - 1) * p := by
    nlinarith [pi_gt_three, sq_nonneg (p - 1 / 2)]
  -- Rational slopes let the quadratic Taylor bound certify both chord endpoints.
  obtain ⟨c, hc, hs⟩ : ∃ c : ℝ, exp (-(c * p)) ≤ 1 - p ∧
      c * p ≤ 4 * p / (π + 2 * (p - 1) * p) := by
    rcases le_or_gt p (1 / 3) with hp₃ | hp₃
    · have he : exp (-(5 / 4 * (1 / 3) : ℝ)) ≤ 1 - 1 / 3 := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        nlinarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4 * (1 / 3))]
      refine ⟨5 / 4, exp_neg_mul_le_one_sub_of_le (by norm_num) he hp.le hp₃, ?_⟩
      rw [le_div_iff₀ hD]
      have hprod : 2 * (p - 1) * p ≤ 0 := by nlinarith
      nlinarith [mul_nonneg hp.le (by linarith [pi_lt_d2] : 0 ≤ 16 / 5 - π)]
    · have he : exp (-(22 / 15 * (1 / 2) : ℝ)) ≤ 1 - 1 / 2 := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        nlinarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 22 / 15 * (1 / 2))]
      refine ⟨22 / 15, exp_neg_mul_le_one_sub_of_le (by norm_num) he hp.le hp₂, ?_⟩
      rw [le_div_iff₀ hD]
      have hprod : 2 * (p - 1) * p ≤ -(4 / 9) := by nlinarith
      nlinarith [mul_nonneg hp.le (by linarith [pi_lt_d2] : 0 ≤ 30 / 11 - (π - 4 / 9))]
  calc
    1 = exp (-(c * p)) * exp (c * p) := by rw [← exp_add, neg_add_cancel, exp_zero]
    _ ≤ (1 - p) * exp (c * p) := by gcongr
    _ ≤ (1 - p) * exp (4 * p / (π + 2 * (p - 1) * p)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 hs) (by linarith)

/-- The exponential-mixture estimate of Latała–Oleszkiewicz, Lemma 10:
for `0 < p ≤ 1/2` and `0 ≤ z`,
`exp (-z / 2) ≤ p * exp (-π * z ^ 2 / (16 * p ^ 2)) + (1 - p)`.
This scalar estimate is used in Gaussian perimeter comparison. -/
public theorem exp_neg_div_two_le_mul_exp_neg_sq_add {p z : ℝ} (hp : 0 < p) (hp₂ : p ≤ 1 / 2)
    (hz : 0 ≤ z) : exp (-z / 2) ≤ p * exp (-π * z ^ 2 / (16 * p ^ 2)) + (1 - p) := by
  have hD : 0 < π + 2 * (p - 1) * p := by
    nlinarith [pi_gt_three, sq_nonneg (p - 1 / 2)]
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
