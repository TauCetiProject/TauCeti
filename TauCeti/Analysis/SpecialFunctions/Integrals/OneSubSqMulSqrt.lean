/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integrals of `(1 - x²)^(3/2)` and `(1 - x²)^(1/2)` over `[0, 1]`

`∫_{-1}^{1} (1 - x²) √(1 - x²) dx = 3π / 8`, and `3π / 16` over `[0, 1]`. Up to scaling, this is
the volume of the region `{(u, y, z) : a u² + κ y² ≤ z ≤ A}` under a paraboloid, sliced in `y`:
each slice of `A - a u² - κ y²` over the `u`-interval where it is nonnegative has area
proportional to `(A - κ y²)^(3/2)`.

In the same way `∫_0^1 √(1 - x²) dx = π / 4` is, up to scaling, the area of the quarter-ellipse
`a u² + κ y² ≤ A`, `u, y ≥ 0`, sliced in `y`. Twice this area, the half-ellipse with `y ≥ 0`, is
the main term in a count of lattice points with positive second coordinate inside an ellipse.

## Main results

* `TauCeti.integral_one_sub_sq_mul_sqrt_one_sub_sq`: the integral over `[-1, 1]`;
* `TauCeti.integral_zero_one_one_sub_sq_mul_sqrt_one_sub_sq`: the integral over `[0, 1]`;
* `TauCeti.integral_mul_sqrt_sub_mul_sq`: the volume `π A² / (4 √(a κ))` under
  `A - a u² - κ y²` over the half-ellipse `a u² + κ y² ≤ A`, `y ≥ 0`, as an integral of its
  slices in `y`.
* `TauCeti.integral_zero_one_sqrt_one_sub_sq`: `∫_0^1 √(1 - x²) dx = π / 4`;
* `TauCeti.integral_sqrt_sub_mul_sq_div`: the area `π A / (4 √(a κ))` of the quarter-ellipse
  `a u² + κ y² ≤ A`, `u, y ≥ 0`, as an integral of its slices in `y`.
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

/-- The integral over `[0, 1]` of a continuous even function is half its integral over `[-1, 1]`. -/
private theorem integral_zero_one_eq_half_of_even {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) : ∫ x in (0 : ℝ)..1, f x = (∫ x in (-1 : ℝ)..1, f x) / 2 := by
  have hsym : ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f x := by
    have h := intervalIntegral.integral_comp_neg f (a := 0) (b := 1)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ ↦ he x
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := -1) (b := 0) (c := 1)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), hsym]
  ring

/-- The rescaling `y = √(A / κ) s` of an integral over `y ∈ [0, √(A / κ)]` of a function of
`A - κ y²`, which becomes `A (1 - s²)`. -/
private theorem integral_comp_sub_mul_sq {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (g : ℝ → ℝ) :
    ∫ y in (0 : ℝ)..√(A / κ), g (A - κ * y ^ 2) =
      √(A / κ) * ∫ s in (0 : ℝ)..1, g (A * (1 - s ^ 2)) := by
  rcases hA.eq_or_lt with rfl | hA
  · simp
  set Y := √(A / κ) with hY
  have hY0 : 0 < Y := Real.sqrt_pos.2 (div_pos hA hκ)
  have hκY : κ * Y ^ 2 = A := by
    rw [hY, Real.sq_sqrt (div_nonneg hA.le hκ.le)]
    field_simp
  have h1 (s : ℝ) : A - κ * (Y * s) ^ 2 = A * (1 - s ^ 2) := by
    rw [← hκY]
    ring
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun y : ℝ ↦ g (A - κ * y ^ 2)) hY0.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, h1] at hscale
  rw [hscale, smul_eq_mul, mul_inv_cancel_left₀ hY0.ne']

/-- The product `√(A / a) √(A / κ)` of the semi-axes of the ellipse `a u² + κ y² = A`. -/
private theorem sqrt_div_mul_sqrt_div {a κ A : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hA : 0 ≤ A) :
    √(A / a) * √(A / κ) = A / √(a * κ) := by
  rw [← Real.sqrt_mul (div_nonneg hA ha), div_mul_div_comm, Real.sqrt_div' _ (mul_nonneg ha hκ),
    Real.sqrt_mul_self hA]

/-- `∫_0^1 (1 - x²) √(1 - x²) dx = 3π / 16`, half of `integral_one_sub_sq_mul_sqrt_one_sub_sq`
since the integrand is even. -/
theorem integral_zero_one_one_sub_sq_mul_sqrt_one_sub_sq :
    ∫ x in (0 : ℝ)..1, (1 - x ^ 2) * √(1 - x ^ 2) = 3 * π / 16 := by
  rw [integral_zero_one_eq_half_of_even (by fun_prop) fun x ↦ by rw [even_two.neg_pow],
    integral_one_sub_sq_mul_sqrt_one_sub_sq]
  ring

/-- The volume under `A - a u² - κ y²` over the half-ellipse `a u² + κ y² ≤ A`, `y ≥ 0`, computed
slice by slice: the slice at height `y` has area `(4 / 3) (A - κ y²) √((A - κ y²) / a)`, and the
integral of these areas over `y ∈ [0, √(A / κ)]` is `π A² / (4 √(a κ))`. -/
theorem integral_mul_sqrt_sub_mul_sq {a κ A : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∫ y in (0 : ℝ)..√(A / κ), 4 / 3 * (A - κ * y ^ 2) * √((A - κ * y ^ 2) / a) =
      π * A ^ 2 / (4 * √(a * κ)) := by
  have h := integral_comp_sub_mul_sq hκ hA fun u ↦ 4 / 3 * u * √(u / a)
  beta_reduce at h
  have hfun : (fun s : ℝ ↦ 4 / 3 * (A * (1 - s ^ 2)) * √(A * (1 - s ^ 2) / a)) =
      fun s ↦ 4 / 3 * A * √(A / a) * ((1 - s ^ 2) * √(1 - s ^ 2)) := by
    funext s
    rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg hA ha.le)]
    ring
  rw [h, hfun, intervalIntegral.integral_const_mul,
    integral_zero_one_one_sub_sq_mul_sqrt_one_sub_sq,
    show √(A / κ) * (4 / 3 * A * √(A / a) * (3 * π / 16)) =
      π * A / 4 * (√(A / a) * √(A / κ)) by ring,
    sqrt_div_mul_sqrt_div ha.le hκ.le hA]
  ring

/-- `∫_0^1 √(1 - x²) dx = π / 4`, half of `integral_sqrt_one_sub_sq` since the integrand is even:
the area of a quarter of the unit disc. -/
theorem integral_zero_one_sqrt_one_sub_sq : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = π / 4 := by
  rw [integral_zero_one_eq_half_of_even (by fun_prop) fun x ↦ by rw [even_two.neg_pow],
    integral_sqrt_one_sub_sq]
  ring

/-- The area of the quarter-ellipse `a u² + κ y² ≤ A`, `u, y ≥ 0`, computed slice by slice: the
slice at height `y` has length `√((A - κ y²) / a)`, and the integral of these lengths over
`y ∈ [0, √(A / κ)]` is `π A / (4 √(a κ))`. -/
theorem integral_sqrt_sub_mul_sq_div {a κ A : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∫ y in (0 : ℝ)..√(A / κ), √((A - κ * y ^ 2) / a) = π * A / (4 * √(a * κ)) := by
  have h := integral_comp_sub_mul_sq hκ hA fun u ↦ √(u / a)
  beta_reduce at h
  have hfun : (fun s : ℝ ↦ √(A * (1 - s ^ 2) / a)) = fun s ↦ √(A / a) * √(1 - s ^ 2) := by
    funext s
    rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg hA ha.le)]
  rw [h, hfun, intervalIntegral.integral_const_mul, integral_zero_one_sqrt_one_sub_sq,
    show √(A / κ) * (√(A / a) * (π / 4)) = π / 4 * (√(A / a) * √(A / κ)) by ring,
    sqrt_div_mul_sqrt_div ha.le hκ.le hA]
  ring

end TauCeti
