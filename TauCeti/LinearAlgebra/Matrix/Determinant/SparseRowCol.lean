/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants with a sparse first row and column

Let `M` be a square matrix over a commutative ring indexed by `Fin (k + 2)` whose row `0` and
column `0` vanish beyond their first two entries. Expanding along row `0` and then along the
column `0` of the one surviving off-diagonal minor gives
`det M = M₀₀ det M[≥1] - M₀₁ M₁₀ det M[≥2]`, where `M[≥i]` deletes the first `i` rows and
columns.

## Main results

* `Matrix.det_eq_sub_of_sparse_row_col`: the two-term expansion.

The proof is adapted from `ASGT.Matrix.det_of_sparse_zero_row_col` in
`ASGT/GraphPolynomials/Characteristic.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **The sparse expansion.** If the row `0` and the column `0` of `M` vanish beyond their first
two entries, then `det M = M₀₀ det M[≥1] - M₀₁ M₁₀ det M[≥2]`, where `M[≥1]` and `M[≥2]` delete
the first one and the first two rows and columns. -/
theorem det_eq_sub_of_sparse_row_col {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R)
    (hrow : ∀ i : Fin k, M 0 i.succ.succ = 0) (hcol : ∀ i : Fin k, M i.succ.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      M 0 1 * M 1 0 * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  have hB : (M.submatrix Fin.succ (1 : Fin (k + 2)).succAbove).det =
      M 1 0 * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp [submatrix_submatrix, submatrix_apply, hcol, Fin.succ_zero_eq_one, Function.comp_def]
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hrow, Fin.succ_zero_eq_one, hB, sub_eq_add_neg, mul_assoc]

end Matrix
