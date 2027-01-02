/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Tensor.Form

/-!
# The strings of tensor products of binary forms in small degree

Checks of the normalized strings and their Gram matrix in
`TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Tensor.Form`, in two complex variables
`x = X 0` and `y = X 1`. Each value excludes a plausible wrong normalization.

* For `m = n = 0` the only string vector is `1 ⊗ 1`, of squared norm `1`; the index `k = 1` gives
  `0`.
* For `m = n = 1` the string for `r = 0` is `x ⊗ x`, `(y ⊗ x + x ⊗ y) / 2`, `y ⊗ y`. The first two
  vectors have squared norms `1` and `1 / 2`; without the lowering factorial the second norm would
  be `2`. The string for `r = 1` is `x ⊗ y - y ⊗ x`, of squared norm `2`.
* For `m = 0` and `n = 2` the middle vector of the string is `1 ⊗ x y`, of squared norm `1 / 2`.
* The matrix `diag(2, 3)` multiplies `x ⊗ y - y ⊗ x` by its determinant `6`.
-/

public section

open MvPolynomial Matrix
open scoped TensorProduct

namespace TauCeti.Examples

/-! ### The vectors -/

/-- For `m = n = 0` the string has a single vector. -/
example : polynomialTensorString ℂ 0 0 0 1 = 0 :=
  polynomialTensorString_of_lt (by norm_num)

/-- For `m = n = 1` and `r = 0` the middle vector is `(y ⊗ x + x ⊗ y) / 2`. -/
example : polynomialTensorString ℂ 1 1 0 1 =
    (2 : ℂ)⁻¹ • (X 1 ⊗ₜ X 0 + X 0 ⊗ₜ X 1) := by
  simp [polynomialTensorString_def]

/-- For `m = n = 1` and `r = 0` the last vector is `y ⊗ y`. -/
example : polynomialTensorString ℂ 1 1 0 2 = X 1 ⊗ₜ X 1 := by
  simp [polynomialTensorString_def, pow_two, Nat.descFactorial, ← two_smul ℂ, smul_smul]

/-- For `m = 0` and `n = 2` the middle vector is `1 ⊗ x y`. -/
example : polynomialTensorString ℂ 0 2 0 1 = 1 ⊗ₜ (X 0 * X 1) := by
  have h : polynomialMonomial ℂ 2 1 = X 0 * X 1 := by simp [polynomialMonomial_of_le]
  simp [polynomialTensorString_def, ← polynomialMonomial_zero_right, h]

/-- The matrix `diag(2, 3)` multiplies `x ⊗ y - y ⊗ x` by its determinant `6`. -/
example : Algebra.TensorProduct.map (polynomialAction (diagonal ![(2 : ℂ), 3]))
    (polynomialAction (diagonal ![(2 : ℂ), 3])) (polynomialTensorString ℂ 1 1 1 0) =
      (6 : ℂ) • polynomialTensorString ℂ 1 1 1 0 := by
  rw [map_polynomialAction_polynomialTensorString]
  norm_num

/-! ### The Gram matrix -/

/-- For `m = n = 0` the vector `1 ⊗ 1` has squared norm `1`. -/
example : (polynomialForm 0).sesqTmul (polynomialForm 0) (polynomialTensorString ℂ 0 0 0 0)
    (polynomialTensorString ℂ 0 0 0 0) = 1 := by
  rw [sesqTmul_polynomialForm_polynomialTensorString le_rfl le_rfl]
  norm_num

/-- For `m = n = 1` the vector `x ⊗ x` has squared norm `1`. -/
example : (polynomialForm 1).sesqTmul (polynomialForm 1) (polynomialTensorString ℂ 1 1 0 0)
    (polynomialTensorString ℂ 1 1 0 0) = 1 := by
  rw [sesqTmul_polynomialForm_polynomialTensorString (by norm_num) (by norm_num)]
  norm_num [Nat.factorial]

/-- For `m = n = 1` the vector `(y ⊗ x + x ⊗ y) / 2` has squared norm `1 / 2`. -/
example : (polynomialForm 1).sesqTmul (polynomialForm 1) (polynomialTensorString ℂ 1 1 0 1)
    (polynomialTensorString ℂ 1 1 0 1) = 1 / 2 := by
  rw [sesqTmul_polynomialForm_polynomialTensorString (by norm_num) (by norm_num)]
  norm_num [Nat.factorial]

/-- For `m = n = 1` the vector `x ⊗ y - y ⊗ x` has squared norm `2`. -/
example : (polynomialForm 1).sesqTmul (polynomialForm 1) (polynomialTensorString ℂ 1 1 1 0)
    (polynomialTensorString ℂ 1 1 1 0) = 2 := by
  rw [sesqTmul_polynomialForm_polynomialTensorString (by norm_num) (by norm_num)]
  norm_num [Nat.factorial]

/-- For `m = n = 1` the vectors `(y ⊗ x + x ⊗ y) / 2` and `x ⊗ y - y ⊗ x`, of the same weight, are
orthogonal. -/
example : (polynomialForm 1).sesqTmul (polynomialForm 1) (polynomialTensorString ℂ 1 1 0 1)
    (polynomialTensorString ℂ 1 1 1 0) = 0 := by
  rw [sesqTmul_polynomialForm_polynomialTensorString (by norm_num) (by norm_num)]
  norm_num

/-- For `m = 0` and `n = 2` the vector `1 ⊗ x y` has squared norm `1 / 2`. -/
example : (polynomialForm 0).sesqTmul (polynomialForm 2) (polynomialTensorString ℂ 0 2 0 1)
    (polynomialTensorString ℂ 0 2 0 1) = 1 / 2 := by
  rw [sesqTmul_polynomialForm_polynomialTensorString (by norm_num) (by norm_num)]
  norm_num [Nat.factorial]

end TauCeti.Examples
