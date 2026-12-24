/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Biadditive matrix operations

Matrix multiplication as a pairing of additive monoids for use in convolution, and the evaluation
of polynomials at left and right multiplication by a square matrix on rectangular matrices
(`Matrix.aeval_mulLeftLinearMap`, `Matrix.aeval_mulRightLinearMap`).
-/

public section

namespace Matrix

/-- Matrix multiplication as a biadditive map. -/
def mulAddMonoidHom {R m n l : Type*}
    [NonUnitalNonAssocSemiring R] [Fintype n] :
    Matrix m n R →+ Matrix n l R →+ Matrix m l R :=
  LinearMap.toAddMonoidHom'.comp
    (mulLinearMap ℕ).toAddMonoidHom

@[simp] theorem mulAddMonoidHom_apply {R m n l : Type*}
    [NonUnitalNonAssocSemiring R] [Fintype n]
    (A : Matrix m n R) (B : Matrix n l R) : mulAddMonoidHom A B = A * B := (rfl)

section Polynomial

open Polynomial

variable {R l m : Type*} [CommSemiring R] [Fintype m] [DecidableEq m]

/-- Evaluating a polynomial at left multiplication by a square matrix `Y` on rectangular matrices
gives left multiplication by its value at `Y`. -/
@[simp]
theorem aeval_mulLeftLinearMap (Y : Matrix m m R) (q : R[X]) :
    aeval (mulLeftLinearMap l R Y) q = mulLeftLinearMap l R (aeval Y q) := by
  ext Λ : 1
  simp [aeval_eq_sum_range, Matrix.sum_mul, Matrix.smul_mul]

/-- Evaluating a polynomial at right multiplication by a square matrix `X` on rectangular matrices
gives right multiplication by its value at `X`. -/
@[simp]
theorem aeval_mulRightLinearMap (X : Matrix m m R) (q : R[X]) :
    aeval (mulRightLinearMap l R X) q = mulRightLinearMap l R (aeval X q) := by
  ext Λ : 1
  simp [aeval_eq_sum_range, Matrix.mul_sum, Matrix.mul_smul]

end Polynomial

end Matrix
