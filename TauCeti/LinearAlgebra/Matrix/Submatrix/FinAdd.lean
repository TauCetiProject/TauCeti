/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Fin.Basic

/-!
# Blocks of matrices indexed by `Fin (m + n)`

The rows and columns of a matrix indexed by `Fin (m + n)` fall into two blocks, selected by the
submatrices along `Fin.castAdd n` and `Fin.natAdd m`. A matrix product over `Fin (m + n)` is the sum
of the products over the two blocks, and the off-diagonal blocks of the identity matrix vanish. The
diagonal blocks of the identity matrix are identity matrices by `Matrix.submatrix_one`.

## Main results

* `Matrix.submatrix_castAdd_mul_add_submatrix_natAdd_mul`: a matrix product over `Fin (m + n)` is
  the sum of the products over the two blocks of indices.
* `Matrix.one_submatrix_castAdd_natAdd`, `Matrix.one_submatrix_natAdd_castAdd`: the off-diagonal
  blocks of the identity matrix of size `m + n` vanish.
-/

public section

namespace Matrix

/-- The rows of the identity matrix in the first block vanish on the columns in the second. -/
@[simp]
theorem one_submatrix_castAdd_natAdd {R : Type*} {m n : ℕ} [Zero R] [One R] :
    (1 : Matrix (Fin (m + n)) (Fin (m + n)) R).submatrix (Fin.castAdd n) (Fin.natAdd m) = 0 := by
  ext i j
  simp [Fin.castAdd_ne_natAdd]

/-- The rows of the identity matrix in the second block vanish on the columns in the first. -/
@[simp]
theorem one_submatrix_natAdd_castAdd {R : Type*} {m n : ℕ} [Zero R] [One R] :
    (1 : Matrix (Fin (m + n)) (Fin (m + n)) R).submatrix (Fin.natAdd m) (Fin.castAdd n) = 0 := by
  ext i j
  simp [Fin.natAdd_ne_castAdd]

/-- A matrix product over `Fin (m + n)` is the sum of the products over the first `m` and over the
last `n` indices. -/
theorem submatrix_castAdd_mul_add_submatrix_natAdd_mul {R ι κ : Type*} {m n : ℕ}
    [NonUnitalNonAssocSemiring R] (M : Matrix ι (Fin (m + n)) R) (N : Matrix (Fin (m + n)) κ R) :
    M.submatrix id (Fin.castAdd n) * N.submatrix (Fin.castAdd n) id +
      M.submatrix id (Fin.natAdd m) * N.submatrix (Fin.natAdd m) id = M * N := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_add]

end Matrix
