/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Entrywise products of matrix products

The entrywise (Hadamard) product of two matrix products `L * R` and `L' * R'` is again a matrix
product, through the product of the two inner index types. The left factor has the entrywise
products of the columns of `L` and `L'`, and the right factor has the entrywise products of the
rows of `R` and `R'`. This factorization gives the rank bounds for entrywise products in
`TauCeti.LinearAlgebra.Matrix.Rank.Hadamard`.

## Main results

* `Matrix.mul_hadamard_mul`: `(L * R) ⊙ (L' * R')` factors through the product of the inner
  index types.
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

end Matrix
