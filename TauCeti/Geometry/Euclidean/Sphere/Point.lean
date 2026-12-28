/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Points of the unit sphere in polar coordinates

`TauCeti.spherePoint θ ϕ` is the point `(sin θ cos ϕ, sin θ sin ϕ, cos θ)` of the unit sphere
`S² ⊂ ℝ³` with polar angle `θ`, measured from the north pole `e₃`, and azimuth `ϕ`. It is defined
for all real `θ` and `ϕ`.

## Main definitions

* `TauCeti.spherePoint θ ϕ`: the point of `S²` with polar angle `θ` and azimuth `ϕ`.

## Main results

* `TauCeti.norm_spherePoint`: `spherePoint θ ϕ` has norm `1`.
* `TauCeti.spherePoint_zero_add_I_mul_one`, `TauCeti.spherePoint_zero_sub_I_mul_one`: at
  `spherePoint θ ϕ`, `x₁ ± i x₂ = sin θ e^{±iϕ}`.
-/

public section

namespace TauCeti

/-- The point `(sin θ cos ϕ, sin θ sin ϕ, cos θ)` of the unit sphere of `ℝ³`, with polar angle `θ`
and azimuth `ϕ`. -/
noncomputable def spherePoint (θ ϕ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos ϕ, Real.sin θ * Real.sin ϕ, Real.cos θ]

/-- The first coordinate of `spherePoint θ ϕ` is `sin θ cos ϕ`. -/
@[simp]
theorem spherePoint_apply_zero (θ ϕ : ℝ) : spherePoint θ ϕ 0 = Real.sin θ * Real.cos ϕ := (rfl)

/-- The second coordinate of `spherePoint θ ϕ` is `sin θ sin ϕ`. -/
@[simp]
theorem spherePoint_apply_one (θ ϕ : ℝ) : spherePoint θ ϕ 1 = Real.sin θ * Real.sin ϕ := (rfl)

/-- The third coordinate of `spherePoint θ ϕ` is `cos θ`. -/
@[simp]
theorem spherePoint_apply_two (θ ϕ : ℝ) : spherePoint θ ϕ 2 = Real.cos θ := (rfl)

/-- `spherePoint θ ϕ` lies on the unit sphere. -/
@[simp]
theorem norm_spherePoint (θ ϕ : ℝ) : ‖spherePoint θ ϕ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [spherePoint_apply_zero, spherePoint_apply_one, spherePoint_apply_two,
    Real.norm_eq_abs, sq_abs]
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq ϕ + Real.sin_sq_add_cos_sq θ

open Complex

/-- On the unit sphere, `x₁ + i x₂ = sin θ e^{iϕ}` at polar angle `θ` and azimuth `ϕ`. -/
theorem spherePoint_zero_add_I_mul_one (θ ϕ : ℝ) :
    (spherePoint θ ϕ 0 : ℂ) + I * spherePoint θ ϕ 1 = Real.sin θ * exp (I * ϕ) := by
  rw [mul_comm I (ϕ : ℂ), exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [spherePoint_apply_zero, spherePoint_apply_one, ofReal_mul]
  ring

/-- On the unit sphere, `x₁ - i x₂ = sin θ e^{-iϕ}` at polar angle `θ` and azimuth `ϕ`. -/
theorem spherePoint_zero_sub_I_mul_one (θ ϕ : ℝ) :
    (spherePoint θ ϕ 0 : ℂ) - I * spherePoint θ ϕ 1 = Real.sin θ * exp (-(I * ϕ)) := by
  rw [← mul_neg, ← ofReal_neg, mul_comm I ((-ϕ : ℝ) : ℂ), exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  simp only [spherePoint_apply_zero, spherePoint_apply_one, ofReal_mul, ofReal_neg]
  ring

end TauCeti
