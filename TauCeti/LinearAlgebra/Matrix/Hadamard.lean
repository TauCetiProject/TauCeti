/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Entrywise products of matrix products and of block matrices

The entrywise (Hadamard) product of two matrix products `L * R` and `L' * R'` is again a matrix
product, through the product of the two inner index types. The left factor has the entrywise
products of the columns of `L` and `L'`, and the right factor has the entrywise products of the
rows of `R` and `R'`. This factorization gives the rank bounds for entrywise products in
`TauCeti.LinearAlgebra.Matrix.Rank.Hadamard`. The entrywise product of two block matrices is the
block matrix of the entrywise products of their blocks.

## Main results

* `Matrix.mul_hadamard_mul`: `(L * R) ⊙ (L' * R')` factors through the product of the inner
  index types.
* `Matrix.fromBlocks_hadamard_fromBlocks`: the entrywise product of two block matrices, blockwise.
-/

public section

namespace Matrix

variable {m n ι κ α : Type*} [Fintype ι] [Fintype κ] [NonUnitalCommSemiring α]

/-- The entrywise product of two matrix products is a matrix product through the product of
the two inner index types: the left factor has the entrywise products of the columns of `L`
and `L'`, and the right factor has the entrywise products of the rows of `R` and `R'`. -/
theorem mul_hadamard_mul (L : Matrix m ι α) (R : Matrix ι n α) (L' : Matrix m κ α)
    (R' : Matrix κ n α) :
    (L * R) ⊙ (L' * R') =
      (of fun i (p : ι × κ) => L i p.1 * L' i p.2 : Matrix m (ι × κ) α) *
        (of fun (p : ι × κ) j => R p.1 j * R' p.2 j : Matrix (ι × κ) n α) := by
  ext i j
  simp only [hadamard_apply, Matrix.mul_apply, of_apply, Fintype.sum_prod_type,
    Fintype.sum_mul_sum, mul_mul_mul_comm]

/-- The entrywise product of two block matrices is the block matrix of the entrywise products of
their blocks. -/
@[simp]
theorem fromBlocks_hadamard_fromBlocks {l o β : Type*} [Mul β] (A A' : Matrix n l β)
    (B B' : Matrix n m β) (C C' : Matrix o l β) (D D' : Matrix o m β) :
    fromBlocks A B C D ⊙ fromBlocks A' B' C' D' =
      fromBlocks (A ⊙ A') (B ⊙ B') (C ⊙ C') (D ⊙ D') := by
  ext (i | i) (j | j) <;> simp

/-- The trace of the product of an entrywise product with a matrix, as a double sum:
`tr ((M ⊙ N) P) = ∑ z, ∑ x, M x z * N x z * P z x`. This is `Matrix.sum_hadamard_eq` for
`M ⊙ N` and `Pᵀ`, with the transpose invisible in the symmetric matrix `P`. -/
theorem trace_hadamard_mul {n : Type*} [Fintype n] {β : Type*} [NonUnitalSemiring β]
    (M N P : Matrix n n β) :
    ((M ⊙ N) * P).trace = ∑ z : n, ∑ x : n, M x z * N x z * P z x := by
  conv_lhs => rw [← transpose_transpose P]
  rw [← sum_hadamard_eq (A := M ⊙ N) (B := Pᵀ)]
  simp only [Matrix.hadamard_apply, Matrix.transpose_apply]
  exact Finset.sum_comm.symm

end Matrix
