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
bounds `exp (-z/2)` from below. This scalar estimate is used in the comparison of the
Gaussian perimeters of planar convex hypographs with those of symmetric strips.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, Lemmas 9–10.
-/

open Real

namespace TauCeti.Probability

private theorem exp_neg_planar_slope_le_one_sub {p : ℝ} (hp : 0 ≤ p) (hp₂ : p ≤ 1 / 2) :
    exp (-(if p ≤ 1 / 3 then 5 / 4 else 22 / 15) * p) ≤ 1 - p := by
  -- Rational slopes let the quadratic Taylor bound certify both chord endpoints.
  split_ifs with hp₃
  · have he : exp (-(5 / 12 : ℝ)) ≤ 2 / 3 := by
      rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
      have := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12)
      linarith
    have hc := exp_mul_le_add_mul (by norm_num : (0 : ℝ) < 1 / 3) ⟨hp, hp₃⟩ (-(5 / 4))
    norm_num at hc
    simp only [neg_mul]
    nlinarith [mul_le_mul_of_nonneg_right he hp]
  · have he : exp (-(11 / 15 : ℝ)) ≤ 1 / 2 := by
      rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
      have := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 15)
      linarith
    have hc := exp_mul_le_add_mul (by norm_num : (0 : ℝ) < 1 / 2) ⟨hp, hp₂⟩ (-(22 / 15))
    norm_num at hc
    simp only [neg_mul]
    nlinarith [mul_le_mul_of_nonneg_right he hp]

private theorem one_le_one_sub_mul_exp_planar {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 1 / 2) :
    1 ≤ (1 - p) * exp (4 * p / (π + 2 * (p - 1) * p)) := by
  have hD : 0 < π + 2 * (p - 1) * p := by
    nlinarith [pi_gt_three, sq_nonneg (p - 1 / 2)]
  have hs : (if p ≤ 1 / 3 then 5 / 4 else 22 / 15) * p ≤
      4 * p / (π + 2 * (p - 1) * p) := by
    rw [le_div_iff₀ hD]
    split_ifs with hp₃
    · have hprod : 2 * (p - 1) * p ≤ 0 := by nlinarith
      nlinarith [mul_nonneg hp.le (by linarith [pi_lt_d2] : 0 ≤ 16 / 5 - π)]
    · have hprod : 2 * (p - 1) * p ≤ -(4 / 9) := by nlinarith
      nlinarith [mul_nonneg hp.le (by linarith [pi_lt_d2] : 0 ≤ 30 / 11 - (π - 4 / 9))]
  calc
    1 = exp (-((if p ≤ 1 / 3 then 5 / 4 else 22 / 15) * p)) *
        exp ((if p ≤ 1 / 3 then 5 / 4 else 22 / 15) * p) := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    _ ≤ (1 - p) * exp ((if p ≤ 1 / 3 then 5 / 4 else 22 / 15) * p) := by
      gcongr
      simpa only [neg_mul] using exp_neg_planar_slope_le_one_sub hp.le hp₂
    _ ≤ (1 - p) * exp (4 * p / (π + 2 * (p - 1) * p)) := by
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hs) (by linarith)

/-- The exponential-mixture estimate of Latała–Oleszkiewicz, Lemma 10. It controls the
scalar exponential expression arising in Gaussian perimeter comparison. -/
public theorem exp_neg_div_two_le_mul_exp_neg_sq_add {p z : ℝ} (hp : 0 < p) (hp₂ : p ≤ 1 / 2)
    (hz : 0 ≤ z) : exp (-z / 2) ≤ p * exp (-π * z ^ 2 / (16 * p ^ 2)) + (1 - p) := by
  have hD : 0 < π + 2 * (p - 1) * p := by
    nlinarith [pi_gt_three, sq_nonneg (p - 1 / 2)]
  suffices h : 1 ≤ p * exp (z / 2 - π * z ^ 2 / (16 * p ^ 2)) +
      (1 - p) * exp (z / 2) by
    apply (mul_le_mul_iff_left₀ (exp_pos (z / 2))).mp
    rw [← exp_add, show -z / 2 + z / 2 = 0 by ring, exp_zero, add_mul,
      mul_assoc, ← exp_add,
      show -π * z ^ 2 / (16 * p ^ 2) + z / 2 =
        z / 2 - π * z ^ 2 / (16 * p ^ 2) by ring]
    exact h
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
