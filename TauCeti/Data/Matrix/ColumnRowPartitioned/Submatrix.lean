/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.ColumnRowPartitioned

/-!
# Submatrices of a matrix with an appended column

`Matrix.snocCol Y v`, defined in `TauCeti.Data.Matrix.ColumnRowPartitioned`, is the matrix
with the columns of `Y` followed by the column `v`. Deleting its last column gives back `Y`, and
deleting an earlier column deletes that column of `Y`.

## Main results

* `Matrix.snocCol_submatrix_castSucc`: deleting the last column.
* `Matrix.snocCol_submatrix_castSucc_succAbove`: deleting an earlier column.
-/

public section

namespace Matrix

variable {R m : Type*} {n : ℕ}

-- `simp` rewrites `(Fin.last n).succAbove` to `Fin.castSucc` by `Fin.succAbove_last`
/-- Deleting the last column of `Matrix.snocCol Y v` gives back `Y`. -/
@[simp]
theorem snocCol_submatrix_castSucc (Y : Matrix m (Fin n) R) (v : m → R) :
    (snocCol Y v).submatrix id Fin.castSucc = Y := by
  ext i j
  simp

/-- Deleting a column of `Matrix.snocCol Y v` other than the last one deletes this column
of `Y`. -/
@[simp]
theorem snocCol_submatrix_castSucc_succAbove (Y : Matrix m (Fin (n + 1)) R) (v : m → R)
    (j : Fin (n + 1)) :
    (snocCol Y v).submatrix id j.castSucc.succAbove =
      snocCol (Y.submatrix id j.succAbove) v := by
  ext i k
  cases k using Fin.lastCases with
  | last => simp [Fin.succAbove_of_le_castSucc, Fin.le_last]
  | cast k => simp [Fin.castSucc_succAbove_castSucc]

end Matrix
