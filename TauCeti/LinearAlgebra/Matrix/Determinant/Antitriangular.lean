/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.Perm.Inversion

/-!
# The determinant of an antitriangular matrix

A square matrix `M` indexed by `Fin n` is *antitriangular* when its entries strictly below the
antidiagonal vanish: `M i j = 0` whenever `n ≤ i + j`. Reversing the order of its columns makes
it upper triangular, so its determinant is `(-1) ^ (n choose 2)` times the product of its
antidiagonal entries `M i (n - 1 - i)`.

## Main results

* `Matrix.det_of_antitriangular`: the determinant of an antitriangular matrix.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The determinant of an antitriangular matrix.** If the entries of `M` strictly below the
antidiagonal vanish, then `det M` is `(-1) ^ (n choose 2)` times the product of the antidiagonal
entries `M i (n - 1 - i)`. -/
theorem det_of_antitriangular {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ i j : Fin n, n ≤ (i : ℕ) + j → M i j = 0) :
    M.det = (-1) ^ n.choose 2 * ∏ i, M i i.rev := by
  -- Reversing the columns gives an upper triangular matrix with diagonal `M i i.rev`.
  have htri : (M.submatrix id Fin.revPerm).IsUpperTriangular := by
    intro i j hij
    simp only [submatrix_apply, id_eq, Fin.revPerm_apply]
    rw [id_eq, id_eq, Fin.lt_def] at hij
    exact hM _ _ (by simp only [Fin.val_rev]; omega)
  have h := det_permute' Fin.revPerm M
  rw [det_of_isUpperTriangular htri, Fin.sign_revPerm] at h
  simp only [submatrix_apply, id_eq, Fin.revPerm_apply] at h
  push_cast at h
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end Matrix
