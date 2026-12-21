/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Entrywise products of matrix products, traces and block matrices

The entrywise (Hadamard) product of two matrix products `L * R` and `L' * R'` is again a matrix
product, through the product of the two inner index types. The left factor has the entrywise
products of the columns of `L` and `L'`, and the right factor has the entrywise products of the
rows of `R` and `R'`. This factorization gives the rank bounds for entrywise products in
`TauCeti.LinearAlgebra.Matrix.Rank.Hadamard`. The trace of the product of an entrywise product
with a matrix is the double sum of the entrywise product of its two factors against that matrix.
The entrywise product of two block matrices is the block matrix of the entrywise products of
their blocks.

## Main results

* `Matrix.mul_hadamard_mul`: `(L * R) ⊙ (L' * R')` factors through the product of the inner
  index types.
* `Matrix.fromBlocks_hadamard_fromBlocks`: the entrywise product of two block matrices, blockwise.
* `Matrix.trace_hadamard_mul`: `tr ((M ⊙ N) P) = ∑ z, ∑ x, M x z * N x z * P z x`.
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
`tr ((M ⊙ N) P) = ∑ z, ∑ x, M x z * N x z * P z x`. -/
theorem trace_hadamard_mul {p q : Type*} [Fintype p] [Fintype q] {β : Type*}
    [AddCommMonoid β] [Mul β] (M N : Matrix p q β) (P : Matrix q p β) :
    ((M ⊙ N) * P).trace = ∑ z : q, ∑ x : p, M x z * N x z * P z x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.hadamard_apply]
  exact Finset.sum_comm

end Matrix
