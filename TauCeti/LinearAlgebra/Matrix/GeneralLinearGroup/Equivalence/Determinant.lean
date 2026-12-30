/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# The determinant of right multiplication on rectangular matrices

Right multiplication by `g ∈ GLₙ(R)` is an invertible linear map on the `m × n` matrices over a
commutative ring `R`. This file computes its determinant.

## Main results

* `Matrix.GeneralLinearGroup.det_mulRightMatrixLinearEquiv`: right multiplication by `g` on `m × n`
  matrices has determinant `(det g) ^ m`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Right multiplication by `g` on `m × n` matrices acts by `g` on each of the `m` rows, so its
determinant is `(det g) ^ m`. -/
@[simp]
theorem det_mulRightMatrixLinearEquiv {m R : Type*} [Fintype m] [CommRing R] (g : GL n R) :
    LinearEquiv.det (mulRightMatrixLinearEquiv m R g) = det g ^ Fintype.card m := by
  let e := Matrix.ofLinearEquiv (m := m) (n := n) (α := R) R
  have h : (mulRightMatrixLinearEquiv m R g : Matrix m n R →ₗ[R] Matrix m n R) =
      e.toLinearMap ∘ₗ (LinearMap.pi fun i ↦
        Matrix.vecMulLinear (g : Matrix n n R) ∘ₗ LinearMap.proj i) ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun X ↦ Matrix.ext fun i j ↦ by
      simp [e, Matrix.mul_apply_eq_vecMul, Matrix.row_def]
  refine Units.ext ?_
  rw [LinearEquiv.coe_det, h, LinearMap.det_conj, LinearMap.det_pi]
  simp [← Matrix.mulVecLin_transpose]

end Matrix.GeneralLinearGroup
