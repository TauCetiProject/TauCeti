/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Vanishing determinants of rectangular products

A square matrix that factors through fewer coordinates has determinant zero over any
commutative ring. Multilinearity expands the determinant into minors with repeated rows;
no field or rank theory is needed. This also handles oversized minors of pairing matrices.
-/

public section

namespace Matrix

/-- A square matrix factoring through a strictly smaller finite index type has determinant
zero, over any commutative ring. -/
theorem det_mul_eq_zero_of_card_lt {R m n : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix n m R) (N : Matrix m n R)
    (h : Fintype.card m < Fintype.card n) : (M * N).det = 0 := by
  classical
  rw [det_mul_eq_sum_prod_mul_det_submatrix]
  apply Finset.sum_eq_zero
  intro f _
  obtain ⟨i, j, hf, hij⟩ := Function.not_injective_iff.mp (Fintype.not_injective_of_card_lt f h)
  have hdet : (N.submatrix f id).det = 0 :=
    det_zero_of_row_eq hij (by
      ext k
      simp only [submatrix_apply, hf])
  rw [hdet, mul_zero]

end Matrix
