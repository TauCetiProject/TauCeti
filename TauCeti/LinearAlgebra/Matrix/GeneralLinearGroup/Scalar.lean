/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Multiplying by a scalar element of the general linear group

Multiplying an element of `GL n R` by the scalar matrix `Matrix.GeneralLinearGroup.scalar n u` of
a unit `u` scales its underlying matrix by `u`: on the left over any semiring, and on the right
over a commutative semiring. Consequently it rescales the congruate `g M gᵀ` of a matrix `M` by `u²`
(`Matrix.GeneralLinearGroup.coe_scalar_mul_mul_mul_transpose`).
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- Left multiplication by the scalar matrix of `u` is scalar multiplication by `u`. -/
theorem coe_scalar_mul [Semiring R] (u : Rˣ) (g : GL n R) :
    ((scalar n u * g : GL n R) : Matrix n n R) = (u : R) • (g : Matrix n n R) := by
  rw [Units.val_mul, coe_scalar, scalar_apply, smul_eq_diagonal_mul]

/-- Right multiplication by the scalar matrix of `u` is scalar multiplication by `u`. -/
theorem coe_mul_scalar [CommSemiring R] (g : GL n R) (u : Rˣ) :
    ((g * scalar n u : GL n R) : Matrix n n R) = (u : R) • (g : Matrix n n R) := by
  rw [Units.val_mul, coe_scalar, scalar_apply, smul_eq_mul_diagonal]

/-- Left multiplication of `g` by the scalar matrix of `u` rescales the congruate `g M gᵀ` by
`u²`. -/
theorem coe_scalar_mul_mul_mul_transpose [CommSemiring R] (u : Rˣ) (g : GL n R)
    (M : Matrix n n R) :
    ((scalar n u * g : GL n R) : Matrix n n R) * M * ((scalar n u * g : GL n R) : Matrix n n R)ᵀ =
      (u : R) ^ 2 • ((g : Matrix n n R) * M * (g : Matrix n n R)ᵀ) := by
  rw [coe_scalar_mul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq]

end Matrix.GeneralLinearGroup
