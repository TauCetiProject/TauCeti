/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The power nonlinearity

The function `TauCeti.Semilinear.powerNonlinearity μ p`, given by `μ |z|^{p-1} z`, is shared by
semilinear wave equations and nonlinear Schrödinger equations. This module defines it and
records its norm, vanishing values, scalar-multiplication form and linear endpoint, without
importing either equation's solution theory.
-/

public section

noncomputable section

namespace TauCeti.Semilinear

/-- The **power nonlinearity** `μ|z|^{p-1}z` of semilinear wave and nonlinear Schrödinger
equations. For `μ > 0` it is defocusing and for `μ < 0` focusing. -/
def powerNonlinearity (μ p : ℝ) (z : ℂ) : ℂ :=
  ((μ * ‖z‖ ^ (p - 1) : ℝ) : ℂ) * z

theorem powerNonlinearity_def (μ p : ℝ) (z : ℂ) :
    powerNonlinearity μ p z = ((μ * ‖z‖ ^ (p - 1) : ℝ) : ℂ) * z :=
  (rfl)

@[simp]
theorem powerNonlinearity_zero (μ p : ℝ) : powerNonlinearity μ p 0 = 0 := by
  simp [powerNonlinearity_def]

/-- With vanishing coupling `μ = 0` the power nonlinearity vanishes. -/
@[simp]
theorem powerNonlinearity_zero_left (p : ℝ) (z : ℂ) : powerNonlinearity 0 p z = 0 := by
  simp [powerNonlinearity_def]

/-- `|μ|z|^{p-1}z| = |μ||z|^p`, for every power `p ≠ 0`. -/
theorem norm_powerNonlinearity (μ : ℝ) {p : ℝ} (hp : p ≠ 0) (z : ℂ) :
    ‖powerNonlinearity μ p z‖ = |μ| * ‖z‖ ^ p := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow hp]
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp [powerNonlinearity_def, Real.rpow_sub_one hz',
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  field_simp

/-- The power nonlinearity as a real scalar multiple of a radial vector field. -/
theorem powerNonlinearity_eq_smul (μ p : ℝ) (z : ℂ) :
    powerNonlinearity μ p z = μ • (‖z‖ ^ (p - 1) • z) := by
  simp [powerNonlinearity_def, Complex.real_smul, mul_assoc]

/-- At the linear endpoint the power nonlinearity is scalar multiplication. -/
@[simp]
theorem powerNonlinearity_one (μ : ℝ) (z : ℂ) :
    powerNonlinearity μ 1 z = μ • z := by
  simp [powerNonlinearity_eq_smul]

end TauCeti.Semilinear
