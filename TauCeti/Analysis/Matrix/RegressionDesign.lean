/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic

/-!
# Dual designs and scaled Gram matrices

For a real design `X` and scaled Gram matrix `G = a • (Xᵀ * X)`, the dual design `X * G⁻¹`
has scaled Gram matrix `G⁻¹`. Thus the diagonal of the inverse gives the squared lengths
of the dual columns in the same normalization.
-/

public section

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- The scaled Gram matrix of the dual design is the inverse of the original scaled Gram
matrix. This also holds for singular Gram matrices, where the inverse is zero. -/
theorem smul_transpose_mul_mul_inv_eq_inv (X : Matrix m ι ℝ) (a : ℝ) :
    let G := a • (Xᵀ * X)
    a • ((X * G⁻¹)ᵀ * (X * G⁻¹)) = G⁻¹ := by
  intro G
  have hG : G.IsHermitian := X.isHermitian_smul_transpose_mul_self a
  calc
    _ = G⁻¹ * G * G⁻¹ := by
      rw [transpose_mul, hG.inv.isSymm.eq]
      simp only [G, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
      rcases G.nonsing_inv_cancel_or_zero with h | h <;> simp [h]

end Matrix
