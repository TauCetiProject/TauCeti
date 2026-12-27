/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quadratic exponential mixtures

For `0 ≤ p ≤ 1/2` and `z ≥ 0`, the mixture
`p * exp (-π * z² / (16 * p²)) + 1 - p` dominates `exp (-z/2)`.
For larger weights we give a sufficient condition in terms of the quadratic scale
and the mixing weight. These estimates are used to compare Gaussian perimeters with strips.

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

/-! ### A criterion for larger weights

Write `d = z - h²` where `h` is the reciprocal of the scale in the quadratic exponential.
After multiplication by `p exp (h²/2)`, the difference of the two exponential terms
becomes `u - u² + u² (1 - exp (-d²/(2h²)))`, with `u = p exp (-d/2)`.
The first two terms contribute at most `1/4`. We bound the remainder by `1/12`.
-/

-- Tangents at 8/5 to exp d and to exp d / d², with weights cancelling their slopes.
private theorem quadratic_mixture_envelope {d : ℝ} (hd : 0 ≤ d) :
    12 * d ^ 2 ≤ (5 + d ^ 2 / 2) * exp d := by
  have he : 123 / 25 ≤ exp (8 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) 7
    norm_num [Finset.sum_range_succ] at h
    linarith
  have ht (x : ℝ) : exp (8 / 5) * (x + 1) ≤ exp (8 / 5 + x) := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
  have hsq : (5 * d / 8) ^ 2 ≤ exp (2 * (5 * d / 8 - 1)) := by
    rw [two_mul, exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (5 * d / 8 - 1)]) 2
  have h₁ := mul_le_mul_of_nonneg_left (ht (-(d - 8 / 5) / 4)) (sq_nonneg (5 * d / 8))
  have h₂ := mul_le_mul_of_nonneg_right hsq (exp_pos (8 / 5 + -(d - 8 / 5) / 4)).le
  rw [← exp_add, show 2 * (5 * d / 8 - 1) + (8 / 5 + -(d - 8 / 5) / 4) = d by ring] at h₂
  have h₃ := ht (d - 8 / 5)
  rw [add_sub_cancel] at h₃
  linarith only [h₁.trans h₂, mul_le_mul_of_nonneg_left h₃ (sq_nonneg d),
    mul_le_mul_of_nonneg_right he (sq_nonneg d), mul_nonneg (sq_nonneg d) (exp_pos d).le,
    sq_nonneg d]

private theorem quadratic_mixture_remainder {p r d : ℝ} (hp : p ^ 2 ≤ 1)
    (hr : 5 * (p * r) ^ 2 ≤ 2) (hd : 0 ≤ d) :
    (p * exp (-d / 2)) ^ 2 * (1 - exp (-r ^ 2 * d ^ 2 / 2)) ≤ 1 / 12 := by
  let v := r ^ 2 * d ^ 2 / 4
  have hv : 0 ≤ v := by unfold v; positivity
  have h := mul_le_mul_of_nonneg_right (Real.one_sub_mul_exp_le_one_add_mul_exp_neg hv)
    (exp_pos (-v)).le
  rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, mul_one,
    show -v + -v = -r ^ 2 * d ^ 2 / 2 by unfold v; ring] at h
  have hrat : (1 - exp (-r ^ 2 * d ^ 2 / 2)) * (1 + v) ≤ 2 * v := by linarith
  have hvp : p ^ 2 * (2 * v) * (5 + d ^ 2 / 2) ≤ d ^ 2 * (1 + v) := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg d),
      mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ r ^ 2 * d ^ 4)]
  have he : exp (-d / 2) ^ 2 = (exp d)⁻¹ := by
    rw [sq, ← exp_add, show -d / 2 + -d / 2 = -d by ring, exp_neg]
  rw [mul_pow, he, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1 + v) * (5 + d ^ 2 / 2))
  linarith only [mul_le_mul_of_nonneg_left hrat
    (by positivity : 0 ≤ p ^ 2 * (5 + d ^ 2 / 2)), hvp,
    mul_le_mul_of_nonneg_right (quadratic_mixture_envelope hd) (by positivity : 0 ≤ 1 + v)]

/-- When the quadratic exponent is no more negative than the linear one, mixing with
the constant one dominates the linear exponential for any weight at most one. -/
theorem exp_neg_half_le_quadratic_mixture_of_mul_le_one {p r z : ℝ}
    (hp₁ : p ≤ 1) (hz : 0 ≤ z) (hr : r ^ 2 * z ≤ 1) :
    exp (-z / 2) ≤ p * exp (-r ^ 2 * z ^ 2 / 2) + (1 - p) := by
  have he : exp (-z / 2) ≤ exp (-r ^ 2 * z ^ 2 / 2) := by
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hr hz]
  have h₁ : exp (-r ^ 2 * z ^ 2 / 2) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg z)])
  linarith [mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr h₁)]

/-- A sufficient condition for a quadratic exponential mixture to dominate exponential
decay. The weight `p` may exceed one half. The quadratic scale is the reciprocal of `h`. -/
theorem exp_neg_half_le_quadratic_mixture_of_mul_exp_ge {p h z : ℝ}
    (hr : 5 * (p * h⁻¹) ^ 2 ≤ 2)
    (hbound : 1 / 3 ≤ p * (1 - p) * exp (h ^ 2 / 2)) (hz : 0 ≤ z) :
    exp (-z / 2) ≤ p * exp (-(h⁻¹) ^ 2 * z ^ 2 / 2) + (1 - p) := by
  have hpq : 0 < p * (1 - p) :=
    (mul_pos_iff_of_pos_right (exp_pos _)).mp (lt_of_lt_of_le (by norm_num) hbound)
  have hp : 0 < p := by nlinarith [sq_nonneg p]
  have hp₁ : p ≤ 1 := by nlinarith
  have hh : h ≠ 0 := by
    rintro rfl
    norm_num at hbound
    nlinarith [sq_nonneg (p - 1 / 2)]
  rcases le_total z (h ^ 2) with hsmall | hlarge
  · apply exp_neg_half_le_quadratic_mixture_of_mul_le_one hp₁ hz
    rw [inv_pow, inv_mul_eq_div, div_le_one (sq_pos_of_ne_zero hh)]
    exact hsmall
  let d := z - h ^ 2
  let u := p * exp (-d / 2)
  have hrem := quadratic_mixture_remainder (by nlinarith : p ^ 2 ≤ 1) hr
    (sub_nonneg.mpr hlarge)
  have hu : u - u ^ 2 * exp (-(h⁻¹) ^ 2 * d ^ 2 / 2) ≤ 1 / 3 := by
    unfold u d
    linarith only [hrem, sq_nonneg (p * exp (-(z - h ^ 2) / 2) - 1 / 2)]
  have h₁ : exp (-z / 2) * exp (h ^ 2 / 2) = exp (-d / 2) := by
    rw [← exp_add]; unfold d; ring_nf
  have h₂ : exp (-(h⁻¹) ^ 2 * z ^ 2 / 2) * exp (h ^ 2 / 2) =
      exp (-d / 2) ^ 2 * exp (-(h⁻¹) ^ 2 * d ^ 2 / 2) := by
    rw [sq (exp _), ← exp_add, ← exp_add, ← exp_add]
    congr 1
    unfold d
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (mul_pos hp (exp_pos (h ^ 2 / 2)))
  unfold u at hu
  linear_combination hu + hbound + p * h₁ - p ^ 2 * h₂

end TauCeti
