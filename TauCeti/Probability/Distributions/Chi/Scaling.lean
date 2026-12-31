/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Scaling of the chi laws

On `(0, ∞)` the chi law of degree `k > 0` and scale `s > 0` has a density proportional to
`y ^ (k - 1) exp (-y² / (2 s²))`. Without the exponential factor the measure is homogeneous of
degree `k`: the substitution `b = x y` multiplies an integral against it by `x ^ (-k)`. The
statement of this file removes the factor by integrating `exp (y² / (2 s²)) f(x y)`. In this form it
also holds at degree zero, where for `s > 0` the chi law is the point mass at `0`.

The chi laws in matrix models have the scale `1 / √a` for a rate `a`. For `a ≤ 0` this scale is zero
in Lean, and so are the measures.

## Main results

* `TauCeti.Probability.chiMeasure_inv_sqrt_of_nonpos`: at the scale `1 / √a` with `a ≤ 0` the chi
  measure is zero.
* `TauCeti.Probability.lintegral_exp_sq_mul_comp_const_mul_chiMeasure`: the substitution `b = x y`
  for the chi law without its Gaussian factor.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti.Probability

/-- For `a ≤ 0` the scale `(√a)⁻¹` is zero, and so is the chi measure with this scale. -/
theorem chiMeasure_inv_sqrt_of_nonpos {a : ℝ} (ha : a ≤ 0) (k : ℝ) : chiMeasure k (√a)⁻¹ = 0 :=
  chiMeasure_of_scale_nonpos (by rw [sqrt_eq_zero_of_nonpos ha, _root_.inv_zero])

/-- The substitution `b = x y` in the chi density without its Gaussian factor. -/
private theorem chiPDF_mul_exp_sq {k s x : ℝ} (hx : 0 < x) (y : ℝ) :
    chiPDF k s y * ENNReal.ofReal (exp (y ^ 2 / (2 * s ^ 2))) = ENNReal.ofReal (x ^ (1 - k)) *
      (chiPDF k s (x * y) * ENNReal.ofReal (exp ((x * y) ^ 2 / (2 * s ^ 2)))) := by
  by_cases h : 0 < k ∧ 0 < s ∧ 0 < y
  swap
  · have h' : ¬(0 < k ∧ 0 < s ∧ 0 < x * y) := by rwa [mul_pos_iff_of_pos_left hx]
    simp [chiPDF_of_not_pos h, chiPDF_of_not_pos h']
  obtain ⟨hk, hs, hy⟩ := h
  have hexp (z : ℝ) : exp (-(z / s) ^ 2 / 2) * exp (z ^ 2 / (2 * s ^ 2)) = 1 := by
    rw [← exp_add, exp_eq_one_iff]
    field_simp
    ring
  have hpow : x ^ (1 - k) * (x * y / s) ^ (k - 1) = (y / s) ^ (k - 1) := by
    rw [mul_div_assoc, mul_rpow hx.le (by positivity), ← mul_assoc, ← rpow_add hx,
      sub_add_sub_cancel', sub_self, rpow_zero, one_mul]
  rw [chiPDF_of_pos hk hs hy, chiPDF_of_pos hk hs (mul_pos hx hy),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  linear_combination 2 ^ (1 - k / 2) / Gamma (k / 2) / s *
    ((y / s) ^ (k - 1) * hexp y - x ^ (1 - k) * (x * y / s) ^ (k - 1) * hexp (x * y) - hpow)

/-- **Homogeneity of the chi law without its Gaussian factor.** For `x > 0` the substitution
`b = x y` multiplies the integral of `exp (y² / (2 s²)) f(y)` against the chi law of degree `k` and
scale `s` by `x ^ (-k)`. The function `f` need not be measurable, and `k` and `s` are arbitrary: at
degree `0` and scale `s > 0` both sides are `f 0`, and at negative degree or nonpositive scale they
vanish. -/
theorem lintegral_exp_sq_mul_comp_const_mul_chiMeasure {x : ℝ} (hx : 0 < x) (k s : ℝ)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, ENNReal.ofReal (exp (y ^ 2 / (2 * s ^ 2))) * f (x * y) ∂chiMeasure k s =
      ENNReal.ofReal (x ^ (-k)) *
        ∫⁻ b, ENNReal.ofReal (exp (b ^ 2 / (2 * s ^ 2))) * f b ∂chiMeasure k s := by
  rcases le_or_gt s 0 with hs | hs
  · simp [chiMeasure_of_scale_nonpos hs]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [chiMeasure_of_neg hk]
  · simp [chiMeasure_zero hs]
  have hfin : ∀ᵐ y : ℝ, chiPDF k s y < ∞ := .of_forall fun y ↦ by
    rw [chiPDF_eq_ofReal]
    exact ENNReal.ofReal_lt_top
  have hsub := Measure.lintegral_comp_mul_add volume (fun b ↦ chiPDF k s b *
    (ENNReal.ofReal (exp (b ^ 2 / (2 * s ^ 2))) * f b)) hx.ne' 0
  simp only [add_zero, abs_of_pos (inv_pos.2 hx)] at hsub
  simp only [chiMeasure_eq_withDensity hk,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_chiPDF k s) hfin,
    Pi.mul_apply]
  rw [show x ^ (-k) = x ^ (1 - k) * x⁻¹ by rw [← rpow_neg_one x, ← rpow_add hx]; ring_nf,
    ENNReal.ofReal_mul (by positivity), mul_assoc, ← hsub,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc, chiPDF_mul_exp_sq hx]
  ring

end TauCeti.Probability
