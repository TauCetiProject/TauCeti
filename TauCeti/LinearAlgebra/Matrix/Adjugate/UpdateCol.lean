/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Splitting off one column with the adjugate

Let `A` be a square matrix over a commutative ring and `i` an index. Write `A'` for `A` with
column `i` replaced by the standard basis vector `eᵢ`, and `W` for the identity matrix with
column `i` replaced by column `i` of `adj A`. Then

`A * W = A' * diag(1, …, det A, …, 1)`,

with `det A` in position `i`, and `det A' = det W = adj A i i` is the principal cofactor. So
wherever that cofactor is invertible, `A` is a product of two invertible matrices and one
diagonal matrix with a single entry different from `1`, and that entry is the determinant: the
only obstruction to inverting `A` is concentrated in one coordinate of a diagonal torus.

## Main results

* `Matrix.det_updateCol_single_one`: replacing column `j` by `eᵢ` has determinant `adj A j i`.
* `Matrix.mul_updateCol_one_adjugate`: the factorisation `A * W = A' * diag(1, …, det A, …, 1)`.
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Replacing column `j` of `A` by the `i`-th standard basis vector has determinant `adj A j i`.
The row form is `Matrix.adjugate_apply`. -/
theorem det_updateCol_single_one (A : Matrix n n R) (i j : n) :
    (A.updateCol j (Pi.single i 1)).det = A.adjugate j i := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one, col_apply]

/-- **Splitting off one column.** Multiplying `A` by the identity matrix with column `i` replaced
by column `i` of `adj A` gives `A` with column `i` replaced by the `i`-th standard basis vector,
times the diagonal matrix with `det A` in position `i` and `1` elsewhere. -/
theorem mul_updateCol_one_adjugate (A : Matrix n n R) (i : n) :
    A * (1 : Matrix n n R).updateCol i (fun j ↦ A.adjugate j i) =
      A.updateCol i (Pi.single i 1) * diagonal (Function.update 1 i A.det) := by
  have hcol : A *ᵥ (fun j ↦ A.adjugate j i) = A.det • Pi.single i 1 := by
    ext k
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm]
      using congrFun (congrFun (mul_adjugate A) k) i
  rw [mul_updateCol, Matrix.mul_one, hcol]
  ext k l
  rw [mul_diagonal]
  rcases eq_or_ne l i with rfl | hl
  · simp [mul_comm]
  · simp [updateCol_ne hl, Function.update_of_ne hl]

end Matrix
