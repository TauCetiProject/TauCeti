/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Inverses of skew matrices

Let `C` be a skew matrix, `Cᵀ = -C`, and let `A` be the negative of its inverse, `A * C = -1`.
Such pairs occur when a skew form with Gram matrix `A` is inverted, for instance in the kernels of
Pfaffian point processes. Congruence by `C` turns `A` back into `C`, and the entrywise contraction
of `C` and `A` is the size of the matrices.

## Main results

* `Matrix.transpose_mul_mul_mul_of_mul_eq_neg_one`: `(C * M)ᵀ * A * (C * N) = Mᵀ * C * N` for
  matrices `M` and `N` with arbitrary columns.
* `Matrix.trace_transpose_mul_of_mul_eq_neg_one`: the contraction `trace (Cᵀ * A)` is the number of
  rows.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {A C : Matrix n n R}

/-- **Congruence of the negative inverse of a skew matrix.** If `C` is skew and `A * C = -1`, then
`(C * M)ᵀ * A * (C * N) = Mᵀ * C * N`. -/
theorem transpose_mul_mul_mul_of_mul_eq_neg_one {l m : Type*} (hC : Cᵀ = -C) (hAC : A * C = -1)
    (M : Matrix n l R) (N : Matrix n m R) : (C * M)ᵀ * A * (C * N) = Mᵀ * C * N := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAC, transpose_mul, hC]
  simp [Matrix.mul_assoc]

/-- **Contraction of a skew matrix with its negative inverse.** If `C` is skew and `A * C = -1`,
then `trace (Cᵀ * A)`, the sum of the products `C i j * A i j`, is the number of rows. -/
theorem trace_transpose_mul_of_mul_eq_neg_one (hC : Cᵀ = -C) (hAC : A * C = -1) :
    (Cᵀ * A).trace = Fintype.card n := by
  rw [hC, Matrix.neg_mul, trace_neg, trace_mul_comm, hAC, trace_neg, trace_one, neg_neg]

end Matrix
