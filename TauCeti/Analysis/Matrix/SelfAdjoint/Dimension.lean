/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SelfAdjoint
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real dimension of self-adjoint matrices

For `θ = theta 𝕜`, half the real dimension of the field, the real dimension
`coneDim 𝕜 m` is `m + θ m (m - 1)`. The formula `dimDivRank 𝕜 m = 1 + θ (m - 1)`
gives the dimension divided by the rank for positive rank and extends to rank zero.
-/

public section

noncomputable section

open Module

namespace TauCeti.SelfAdjointMatrix

variable (𝕜 : Type*) [RCLike 𝕜] (m : ℕ)

/-- Half the real dimension of the scalar field: `1 / 2` for `ℝ` and `1` for `ℂ`. -/
def theta : ℝ := (finrank ℝ 𝕜 : ℝ) / 2

/-- The constant `θ` is half the real dimension of the field. -/
theorem theta_def : theta 𝕜 = (finrank ℝ 𝕜 : ℝ) / 2 :=
  (rfl)

/-- Over the real numbers `θ = 1 / 2`. -/
@[simp]
theorem theta_real : theta ℝ = 1 / 2 := by
  rw [theta_def, finrank_self, Nat.cast_one]

/-- Over the complex numbers `θ = 1`. -/
@[simp]
theorem theta_complex : theta ℂ = 1 := by
  rw [theta_def, Complex.finrank_real_complex, Nat.cast_ofNat, div_self two_ne_zero]

variable {𝕜 m}

variable (𝕜 m) in
/-- The exponent `h = n / m = 1 + d (m - 1) / 2` of the self-adjoint `m × m` matrices over `𝕜`,
where `d = finrank ℝ 𝕜` and `n = m + d m (m - 1) / 2` is their real dimension. It is
`(m + 1) / 2` for real symmetric and `m` for complex Hermitian matrices. -/
def dimDivRank : ℝ :=
  1 + finrank ℝ 𝕜 * ((m : ℝ) - 1) / 2

/-- The defining formula of `dimDivRank`. -/
theorem dimDivRank_def : dimDivRank 𝕜 m = 1 + finrank ℝ 𝕜 * ((m : ℝ) - 1) / 2 :=
  (rfl)

/-- The exponent of the determinant density in terms of the field constant. -/
theorem dimDivRank_eq_one_add_theta_mul :
    dimDivRank 𝕜 m = 1 + theta 𝕜 * (m - 1) := by
  rw [dimDivRank_def, theta_def]
  ring

/-- For real symmetric matrices, `h = (m + 1) / 2`. -/
@[simp]
theorem dimDivRank_real : dimDivRank ℝ m = (m + 1) / 2 := by
  rw [dimDivRank_def, finrank_self, Nat.cast_one]
  ring

/-- For complex Hermitian matrices, `h = m`. -/
@[simp]
theorem dimDivRank_complex : dimDivRank ℂ m = m := by
  rw [dimDivRank_def, Complex.finrank_real_complex, Nat.cast_ofNat]
  ring

variable (𝕜 m)

/-- The number `m + θ m (m - 1)`, which is the real dimension of the space of self-adjoint `m × m`
matrices over `𝕜`: see `finrank_eq_coneDim`. -/
def coneDim : ℝ := m + theta 𝕜 * m * (m - 1)

/-- The defining formula of `coneDim`. -/
theorem coneDim_def : coneDim 𝕜 m = m + theta 𝕜 * m * (m - 1) :=
  (rfl)

/-- Over the real numbers the dimension is `m (m + 1) / 2`. -/
@[simp]
theorem coneDim_real : coneDim ℝ m = m * (m + 1) / 2 := by
  rw [coneDim_def, theta_real]
  ring

/-- Over the complex numbers the dimension is `m ^ 2`. -/
@[simp]
theorem coneDim_complex : coneDim ℂ m = m ^ 2 := by
  rw [coneDim_def, theta_complex]
  ring

/-- The dimension is `m` times the exponent `h`. -/
theorem coneDim_eq_mul_dimDivRank : coneDim 𝕜 m = m * dimDivRank 𝕜 m := by
  rw [coneDim_def, dimDivRank_eq_one_add_theta_mul]
  ring

/-- `coneDim 𝕜 m` is the real dimension of the space of self-adjoint `m × m` matrices over `𝕜`. -/
theorem finrank_eq_coneDim :
    (finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ) = coneDim 𝕜 m := by
  have h : (m.choose 2 : ℝ) = m * (m - 1) / 2 := Nat.cast_choose_two ℝ m
  rw [selfAdjointCoordinates.toLinearEquiv.finrank_eq, coneDim_def, theta_def]
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, card_finStrictUpper, Nat.nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, h]
  ring

end TauCeti.SelfAdjointMatrix
