/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integral of `(1 - x²)^(3/2)`

`∫_{-1}^{1} (1 - x²) √(1 - x²) dx = 3π / 8`, and `3π / 16` over `[0, 1]`. Up to scaling, this is
the volume of the region `{(u, y, z) : a u² + κ y² ≤ z ≤ A}` under a paraboloid, sliced in `y`:
each slice of `A - a u² - κ y²` over the `u`-interval where it is nonnegative has area
proportional to `(A - κ y²)^(3/2)`.

## Main results

* `TauCeti.integral_one_sub_sq_mul_sqrt_one_sub_sq`: the integral over `[-1, 1]`;
* `TauCeti.integral_zero_one_one_sub_sq_mul_sqrt_one_sub_sq`: the integral over `[0, 1]`;
* `TauCeti.integral_mul_sqrt_sub_mul_sq`: the volume `π A² / (4 √(a κ))` under
  `A - a u² - κ y²` over the half-ellipse `a u² + κ y² ≤ A`, `y ≥ 0`, as an integral of its
  slices in `y`.
-/

public section

open MeasureTheory Real

namespace TauCeti

/-- `∫_{-1}^{1} (1 - x²) √(1 - x²) dx = 3π / 8`, the difference of `∫ √(1 - x²) = π / 2` and of
the second semicircle moment `∫ x² √(1 - x²) = π / 8`. -/
theorem integral_one_sub_sq_mul_sqrt_one_sub_sq :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * √(1 - x ^ 2) = 3 * π / 8 := by
  have h2 := integral_pow_add_two_mul_sqrt_one_sub_sq 0
  have hint (k : ℕ) : IntervalIntegrable (fun x : ℝ ↦ x ^ k * √(1 - x ^ 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k * √(1 - x ^ 2)).intervalIntegrable _ _
  have hsub := intervalIntegral.integral_sub (hint 0) (hint 2)
  simp only [pow_zero, one_mul, integral_sqrt_one_sub_sq] at hsub h2
  rw [show (fun x : ℝ ↦ (1 - x ^ 2) * √(1 - x ^ 2)) =
    fun x ↦ √(1 - x ^ 2) - x ^ 2 * √(1 - x ^ 2) from funext fun x ↦ by ring, hsub]
  norm_num at h2
  linarith

/-- `∫_0^1 (1 - x²) √(1 - x²) dx = 3π / 16`, half of `integral_one_sub_sq_mul_sqrt_one_sub_sq`
since the integrand is even. -/
theorem integral_zero_one_one_sub_sq_mul_sqrt_one_sub_sq :
    ∫ x in (0 : ℝ)..1, (1 - x ^ 2) * √(1 - x ^ 2) = 3 * π / 16 := by
  have hc : Continuous fun x : ℝ ↦ (1 - x ^ 2) * √(1 - x ^ 2) := by fun_prop
  have hsym : ∫ x in (-1 : ℝ)..0, (1 - x ^ 2) * √(1 - x ^ 2) =
      ∫ x in (0 : ℝ)..1, (1 - x ^ 2) * √(1 - x ^ 2) := by
    have h := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ (1 - x ^ 2) * √(1 - x ^ 2)) (a := 0) (b := 1)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp only [even_two.neg_pow]
  have hfull := integral_one_sub_sq_mul_sqrt_one_sub_sq
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hsym] at hfull
  linarith

/-- The volume under `A - a u² - κ y²` over the half-ellipse `a u² + κ y² ≤ A`, `y ≥ 0`, computed
slice by slice: the slice at height `y` has area `(4 / 3) (A - κ y²) √((A - κ y²) / a)`, and the
integral of these areas over `y ∈ [0, √(A / κ)]` is `π A² / (4 √(a κ))`. -/
theorem integral_mul_sqrt_sub_mul_sq {a κ A : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∫ y in (0 : ℝ)..√(A / κ), 4 / 3 * (A - κ * y ^ 2) * √((A - κ * y ^ 2) / a) =
      π * A ^ 2 / (4 * √(a * κ)) := by
  rcases hA.eq_or_lt with rfl | hA
  · simp
  -- rescale `y = Y s` with `κ Y² = A`
  set Y := √(A / κ) with hY
  have hY0 : 0 < Y := Real.sqrt_pos.2 (div_pos hA hκ)
  have hκY : κ * Y ^ 2 = A := by
    rw [hY, Real.sq_sqrt (div_nonneg hA.le hκ.le)]
    field_simp
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun y : ℝ ↦ 4 / 3 * (A - κ * y ^ 2) * √((A - κ * y ^ 2) / a)) hY0.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one] at hscale
  have hfun : (fun s : ℝ ↦ 4 / 3 * (A - κ * (Y * s) ^ 2) * √((A - κ * (Y * s) ^ 2) / a)) =
      fun s ↦ 4 / 3 * A * √(A / a) * ((1 - s ^ 2) * √(1 - s ^ 2)) := by
    funext s
    have h1 : A - κ * (Y * s) ^ 2 = A * (1 - s ^ 2) := by
      rw [← hκY]
      ring
    rw [h1, mul_div_right_comm, Real.sqrt_mul (div_nonneg hA.le ha.le)]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_zero_one_one_sub_sq_mul_sqrt_one_sub_sq,
    smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hY0.ne'] at hscale
  rw [← hscale]
  have hsq : √(A / a) * Y = A / √(a * κ) := by
    rw [eq_div_iff (by positivity), hY, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq_of_pos hA]
    field_simp
  rw [show Y * (4 / 3 * A * √(A / a) * (3 * π / 16)) = π * A / 4 * (√(A / a) * Y) by ring, hsq]
  field_simp

end TauCeti
