/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecialFunctions.Exp.Chord
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quadratic exponential mixtures

For `0 ≤ p ≤ 1/2` and `z ≥ 0`, the mixture
`p * exp (-π * z² / (16 * p²)) + 1 - p` dominates `exp (-z/2)`.
This scalar estimate is used in the comparison of Gaussian perimeters with strips.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, Lemma 10.
-/

public section

open Real

namespace TauCeti

private theorem exp_neg_four_mul_div_le_one_sub {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    exp (-4 * p / (π + 2 * (p - 1) * p)) ≤ 1 - p := by
  have hπ := Real.pi_lt_d2
  have hD : 0 < π + 2 * (p - 1) * p := by
    nlinarith [Real.pi_gt_three, sq_nonneg (p - 1 / 2)]
  -- Rational secants of the exponential give the bound on each weight interval.
  by_cases hthird : p ≤ 1 / 3
  · have hend : exp (-(5 / 12 : ℝ)) ≤ 2 / 3 := by
      rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12) 4
      norm_num [Finset.sum_range_succ] at h
      linarith
    have hc := Real.exp_mul_le_one_sub_mul (x := 3 * p)
      ⟨by positivity, by linarith⟩ (-(5 / 12))
    have harg : -4 * p / (π + 2 * (p - 1) * p) ≤ -(5 / 12) * (3 * p) := by
      rw [div_le_iff₀ hD]
      have hDp : π + 2 * (p - 1) * p ≤ 16 / 5 := by nlinarith
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hDp)]
    exact (exp_le_exp.mpr harg).trans (hc.trans (by nlinarith))
  · have hend : exp (-(5 / 7 : ℝ)) ≤ 1 / 2 := by
      rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 7) 4
      norm_num [Finset.sum_range_succ] at h
      linarith
    have hc := Real.exp_mul_le_one_sub_mul (x := 2 * p)
      ⟨by positivity, by linarith⟩ (-(5 / 7))
    have harg : -4 * p / (π + 2 * (p - 1) * p) ≤ -(5 / 7) * (2 * p) := by
      rw [div_le_iff₀ hD]
      have hprod : (1 - p) * p ≥ 2 / 9 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ p - 1 / 3)
          (by linarith : 0 ≤ 1 / 2 - p)]
      have hDp : π + 2 * (p - 1) * p ≤ 14 / 5 := by nlinarith
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hDp)]
    exact (exp_le_exp.mpr harg).trans (hc.trans (by nlinarith))

/-- **Quadratic exponential mixture bound.** For a weight at most one half, the mixture of
`exp (-π z² / (16 p²))` and one dominates `exp (-z/2)` on the nonnegative half-line. -/
theorem exp_neg_half_le_quadratic_mixture {p z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hz : 0 ≤ z) :
    exp (-z / 2) ≤ p * exp (-π * z ^ 2 / (16 * p ^ 2)) + (1 - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using (exp_le_one_iff.mpr (by linarith : -z / 2 ≤ 0))
  have hD : 0 < π + 2 * (p - 1) * p := by
    nlinarith [Real.pi_gt_three, sq_nonneg (p - 1 / 2)]
  -- Below this cutoff, the first two Taylor bounds leave a nonnegative quadratic.
  by_cases hsmall : z ≤ 8 * p / (π + 2 * (p - 1) * p)
  · have hlin := Real.add_one_le_exp (z / 2 - π * z ^ 2 / (16 * p ^ 2))
    have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ z / 2)
    have hprod : 0 ≤ z * (8 * p - (π + 2 * (p - 1) * p) * z) := by
      apply mul_nonneg hz
      nlinarith [(le_div_iff₀ hD).mp hsmall]
    have hpoly : 1 ≤ p * (z / 2 - π * z ^ 2 / (16 * p ^ 2) + 1) +
        (1 - p) * (1 + z / 2 + (z / 2) ^ 2 / 2) := by
      have heq : p * (z / 2 - π * z ^ 2 / (16 * p ^ 2) + 1) +
          (1 - p) * (1 + z / 2 + (z / 2) ^ 2 / 2) =
          1 + z * (8 * p - (π + 2 * (p - 1) * p) * z) / (16 * p) := by
        field_simp
        ring
      rw [heq]
      linarith [div_nonneg hprod (by positivity : 0 ≤ 16 * p)]
    have hsum : 1 ≤ p * exp (z / 2 - π * z ^ 2 / (16 * p ^ 2)) +
        (1 - p) * exp (z / 2) :=
      hpoly.trans (add_le_add (mul_le_mul_of_nonneg_left hlin hp.le)
        (mul_le_mul_of_nonneg_left hquad (by linarith)))
    have heq : exp (-z / 2) * exp (z / 2) = 1 := by
      rw [← exp_add]
      ring_nf
      exact exp_zero
    have hexp : exp (z / 2 - π * z ^ 2 / (16 * p ^ 2)) =
        exp (z / 2) * exp (-π * z ^ 2 / (16 * p ^ 2)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hexp] at hsum
    nlinarith [exp_pos (z / 2)]
  · calc
      exp (-z / 2) ≤ exp (-4 * p / (π + 2 * (p - 1) * p)) := by
        apply exp_le_exp.mpr
        apply (le_div_iff₀ hD).mpr
        have hsz := (div_lt_iff₀ hD).mp (lt_of_not_ge hsmall)
        nlinarith
      _ ≤ 1 - p := exp_neg_four_mul_div_le_one_sub hp.le hp'
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hp.le (exp_pos _).le)

end TauCeti
