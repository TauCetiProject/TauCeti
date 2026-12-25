/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The maximum of a power times a decaying exponential

For `a > 0` and `r ≥ 0`, the function `x ↦ x^r exp(-a x)` on `[0, ∞)` attains its maximum
`(r / (e a))^r` at `x = r / a`, and `x ↦ x^r exp(-a x²)` attains its maximum
`(r / (2 e a))^{r/2}` at `x = (r / (2a))^{1/2}`. At `r = 0` both maxima are `1`, attained at `0`.

The second function is the Fourier weight of `r` derivatives of the heat flow, so its maximum is
the constant in the `L²` smoothing estimates of the heat semigroup. At `r = 1` and `a = νt` it is
`(2eνt)^{-1/2}`. `TauCeti.exists_rpow_mul_exp_neg_mul_le` deduces that the first function is
bounded, for uses that do not need the constant.

## Main results

* `TauCeti.rpow_mul_exp_neg_mul_le`: `x^r exp(-a x) ≤ (r / (e a))^r` for `x ≥ 0`.
* `Real.div_rpow_mul_exp_neg_mul_div`: at `x = r / a` there is equality.
* `TauCeti.isGreatest_rpow_mul_exp_neg_mul`: `(r / (e a))^r` is the maximum.
* `TauCeti.isGreatest_rpow_mul_exp_neg_mul_sq`: the Gaussian version.
-/

public section

open Real Set

namespace TauCeti

variable {a r : ℝ}

/-- For `a > 0`, `r ≥ 0` and `x ≥ 0`, `x^r exp(-a x) ≤ (r / (e a))^r`. -/
theorem rpow_mul_exp_neg_mul_le {x : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hx : 0 ≤ x) :
    x ^ r * exp (-(a * x)) ≤ (r / (exp 1 * a)) ^ r := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa using mul_nonneg ha.le hx
  -- The case `r = 1` is `y exp(-y) ≤ 1 / e`, applied at `y = a x / r`.
  have hbase : x * exp (-(a / r * x)) ≤ r / (exp 1 * a) := by
    have h := mul_exp_neg_le_exp_neg_one (a / r * x)
    rw [exp_neg 1] at h
    calc x * exp (-(a / r * x)) = r / a * (a / r * x * exp (-(a / r * x))) := by field_simp
      _ ≤ r / a * (exp 1)⁻¹ := by gcongr
      _ = r / (exp 1 * a) := by field_simp
  calc x ^ r * exp (-(a * x)) = (x * exp (-(a / r * x))) ^ r := by
        rw [mul_rpow hx (exp_pos _).le, ← exp_mul]
        congr 2
        field_simp
    _ ≤ (r / (exp 1 * a)) ^ r := by gcongr

/-- The value of `x ↦ x^r exp(-a x)` at `x = r / a` is `(r / (e a))^r`, for all real `a` and `r`.
For `a = 0` both sides are `0^r`, and for `r / a < 0` the powers are those of `Real.rpow`. -/
theorem _root_.Real.div_rpow_mul_exp_neg_mul_div (a r : ℝ) :
    (r / a) ^ r * exp (-(a * (r / a))) = (r / (exp 1 * a)) ^ r := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h : r / (exp 1 * a) = r / a * exp (-1) := by
    rw [exp_neg]
    field_simp
  rw [h, mul_div_cancel₀ _ ha, mul_comm (r / a), Real.mul_rpow_of_nonneg_left (exp_pos _).le,
    ← exp_mul, neg_one_mul, mul_comm]

/-- For `a > 0` and `r ≥ 0`, the maximum of `x ↦ x^r exp(-a x)` over `x ≥ 0` is `(r / (e a))^r`. It
is attained at `x = r / a`. -/
theorem isGreatest_rpow_mul_exp_neg_mul (ha : 0 < a) (hr : 0 ≤ r) :
    IsGreatest ((fun x ↦ x ^ r * exp (-(a * x))) '' Ici 0) ((r / (exp 1 * a)) ^ r) :=
  ⟨⟨r / a, div_nonneg hr ha.le, div_rpow_mul_exp_neg_mul_div a r⟩,
    forall_mem_image.2 fun _ hx ↦ rpow_mul_exp_neg_mul_le ha hr hx⟩

/-- For `a > 0` and `r ≥ 0`, the maximum of `x ↦ x^r exp(-a x²)` over `x ≥ 0` is
`(r / (2 e a))^{r/2}`. It is attained at `x = (r / (2a))^{1/2}`. -/
theorem isGreatest_rpow_mul_exp_neg_mul_sq (ha : 0 < a) (hr : 0 ≤ r) :
    IsGreatest ((fun x ↦ x ^ r * exp (-(a * x ^ 2))) '' Ici 0)
      ((r / (2 * exp 1 * a)) ^ (r / 2)) := by
  have hr₂ : 0 ≤ r / 2 := by positivity
  have hval : r / (2 * exp 1 * a) = r / 2 / (exp 1 * a) := by field_simp
  -- Substitute `y = x²` in `isGreatest_rpow_mul_exp_neg_mul`, with `r / 2` in place of `r`.
  have hsubst : EqOn (fun x : ℝ ↦ x ^ r * exp (-(a * x ^ 2)))
      ((fun y ↦ y ^ (r / 2) * exp (-(a * y))) ∘ fun x ↦ x ^ 2) (Ici 0) := fun x hx ↦ by
    simp only [Function.comp_apply]
    rw [← rpow_natCast, ← rpow_mul hx, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  have hsq : (fun x : ℝ ↦ x ^ 2) '' Ici 0 = Ici 0 := by
    ext y
    exact ⟨fun ⟨x, _, hxy⟩ ↦ hxy ▸ sq_nonneg x, fun hy ↦ ⟨√y, sqrt_nonneg y, sq_sqrt hy⟩⟩
  rw [hval, hsubst.image_eq, image_comp, hsq]
  exact isGreatest_rpow_mul_exp_neg_mul ha hr₂

end TauCeti
