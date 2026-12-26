/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination

/-!
# Spherical coordinates on the unit sphere of `ℝ³`

The point of the unit sphere `S² ⊆ ℝ³` with polar angle `θ` and azimuth `φ` is
`(sin θ cos φ, sin θ sin φ, cos θ)`. Every unit vector is of this form with `θ ∈ [0, π]`: take
`θ = arccos x₃` and `φ = arg (x₁ + i x₂)`.

## Main definitions

* `TauCeti.spherePoint θ φ`: the point of `S²` with polar angle `θ` and azimuth `φ`.

## Main results

* `TauCeti.norm_spherePoint`: `spherePoint θ φ` is a unit vector.
* `TauCeti.spherePoint_zero_add_I_mul_one`, `TauCeti.spherePoint_zero_sub_I_mul_one`: at
  `spherePoint θ φ`, `x₁ ± i x₂ = sin θ e^{±iφ}`.
* `TauCeti.exists_spherePoint_eq`: spherical coordinates of a unit vector.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- The point of the unit sphere `S²` with polar angle `θ` and azimuth `φ`. -/
def spherePoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Unfold `spherePoint θ φ` to its coordinates. -/
theorem spherePoint_def (θ φ : ℝ) :
    spherePoint θ φ =
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] :=
  (rfl)

/-- The first coordinate of `spherePoint θ φ` is `sin θ cos φ`. -/
@[simp]
theorem spherePoint_apply_zero (θ φ : ℝ) : spherePoint θ φ 0 = Real.sin θ * Real.cos φ := by
  simp [spherePoint]

/-- The second coordinate of `spherePoint θ φ` is `sin θ sin φ`. -/
@[simp]
theorem spherePoint_apply_one (θ φ : ℝ) : spherePoint θ φ 1 = Real.sin θ * Real.sin φ := by
  simp [spherePoint]

/-- The third coordinate of `spherePoint θ φ` is `cos θ`. -/
@[simp]
theorem spherePoint_apply_two (θ φ : ℝ) : spherePoint θ φ 2 = Real.cos θ := by
  simp [spherePoint]

/-- At `spherePoint θ φ`, `x₁ + i x₂ = sin θ e^{iφ}`. -/
theorem spherePoint_zero_add_I_mul_one (θ φ : ℝ) :
    (spherePoint θ φ 0 : ℂ) + I * spherePoint θ φ 1 = Real.sin θ * exp (φ * I) := by
  rw [spherePoint_apply_zero, spherePoint_apply_one, exp_mul_I]
  push_cast
  ring

/-- At `spherePoint θ φ`, `x₁ - i x₂ = sin θ e^{-iφ}`. -/
theorem spherePoint_zero_sub_I_mul_one (θ φ : ℝ) :
    (spherePoint θ φ 0 : ℂ) - I * spherePoint θ φ 1 = Real.sin θ * exp (-(φ * I)) := by
  rw [spherePoint_apply_zero, spherePoint_apply_one, ← neg_mul, ← ofReal_neg, exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- `spherePoint θ φ` is a unit vector. -/
@[simp]
theorem norm_spherePoint (θ φ : ℝ) : ‖spherePoint θ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  simp only [spherePoint_apply_zero, spherePoint_apply_one, spherePoint_apply_two,
    Real.norm_eq_abs, sq_abs]
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

/-- **Spherical coordinates.** Every unit vector of `ℝ³` is `spherePoint θ φ` for a polar angle
`θ ∈ [0, π]` and an azimuth `φ`. -/
theorem exists_spherePoint_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    ∃ θ ∈ Set.Icc 0 π, ∃ φ, spherePoint θ φ = x := by
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one] at hx
    simpa only [Real.norm_eq_abs, sq_abs] using hx
  have h2 : x 2 ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  -- the azimuth is the argument of `x₁ + i x₂`, whose modulus is `sin θ`
  obtain ⟨z, hre, him⟩ : ∃ z : ℂ, z.re = x 0 ∧ z.im = x 1 := ⟨⟨x 0, x 1⟩, rfl, rfl⟩
  have hz : ‖z‖ = Real.sin (Real.arccos (x 2)) := by
    rw [Real.sin_arccos, Complex.norm_def, Complex.normSq_apply, hre, him]
    congr 1
    linarith
  refine ⟨Real.arccos (x 2), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, arg z, ?_⟩
  ext j
  fin_cases j
  · simp [← hz, hre]
  · simp [← hz, him]
  · simp [Real.cos_arccos h2.1 h2.2]

end TauCeti
