/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cofactor expansion for a sparse row

If a row of a square matrix over a commutative ring vanishes outside one
column, `Matrix.det_eq_neg_one_pow_mul_elem_mul_det_submatrix_succAbove_of_row`
expresses its determinant as the signed product of that entry and its minor.
In particular, this reduces a bordered matrix with an adjoined unit row to
the determinant of its minor.
-/

public section

namespace Matrix

/-- A row supported at one column reduces the determinant to its element times a signed minor. -/
theorem det_eq_neg_one_pow_mul_elem_mul_det_submatrix_succAbove_of_row
    {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (i j : Fin (N + 1)) (hzero : ∀ c, c ≠ j → A i c = 0) :
    A.det = (-1) ^ (i.val + j.val) * A i j *
      (A.submatrix i.succAbove j.succAbove).det := by
  rw [Matrix.det_succ_row A i, Finset.sum_eq_single j]
  · intro c _ hc
    rw [hzero c hc, mul_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ j)).elim

end Matrix
