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

Matrix multiplication as a pairing of additive monoids for use in convolution.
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

open Polynomial

section Bilinear

variable {R l m : Type*} [CommSemiring R]

/-- Evaluating a polynomial at left multiplication by a square matrix `Y` on `l × m` matrices
gives left multiplication by its value at `Y`. -/
@[simp]
theorem aeval_mulLeftLinearMap [Fintype l] [DecidableEq l] (Y : Matrix l l R) (p : R[X]) :
    aeval (mulLeftLinearMap m R Y) p = mulLeftLinearMap m R (aeval Y p) := by
  ext Λ : 1
  simp [aeval_eq_sum_range, Matrix.sum_mul]

/-- Evaluating a polynomial at right multiplication by a square matrix `X` on `l × m` matrices
gives right multiplication by its value at `X`. -/
@[simp]
theorem aeval_mulRightLinearMap [Fintype m] [DecidableEq m] (X : Matrix m m R) (p : R[X]) :
    aeval (mulRightLinearMap l R X) p = mulRightLinearMap l R (aeval X p) := by
  ext Λ : 1
  simp [aeval_eq_sum_range, Matrix.mul_sum]

end Bilinear

end Matrix
