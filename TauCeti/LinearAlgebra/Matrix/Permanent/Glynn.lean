/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
import TauCeti.LinearAlgebra.Matrix.Permanent.Basic
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Glynn's formula for the permanent

Glynn's formula expresses a power of two times the permanent of a square matrix over a
commutative ring as a sum over choices of column signs. Each choice contributes the product
of the signs times the product of the signed row sums. Reversing all signs preserves the
summand, so for a nonempty matrix one can fix any one sign and use just half the terms.

## Main results

* `Matrix.permanent_glynn` gives the sum with one specified sign fixed at `1`.
  For a matrix of size `n` this is `2 ^ (n - 1)` times its permanent.
* `Matrix.permanent_glynn_all` gives the sum over all signs. This is `2 ^ n` times the
  permanent, including when the index type is empty.

## The sign convention

A choice of signs is a function `δ` from the column indices to `Bool`. Write `ε true = 1`
and `ε false = -1`. The two choices remain distinct as indices even in characteristic two.
With this convention `Matrix.glynnSummand` is
`(∏ k, ε (δ k)) * ∏ i, ∑ j, ε (δ j) * A i j`.

For example, for two rows `(a,b)` and `(c,d)` and the first sign fixed at `1`, the
two summands are `(a + b) * (c + d)` and `-(a - b) * (c - d)`. Their sum is
`2 * (a * d + b * c)`. In characteristic two this identity still holds, though the
sum no longer determines the permanent.

## Argument

Chabaud, Deshpande and Mehraban state the formulas with division by the number of sign
vectors. Here we keep that factor on the permanent side. This also covers rings in which
multiplication by two has a kernel.

Both formulas are signed polarization,
`MultilinearMap.sum_filter_neg_one_pow_card_smul_apply_sum_ite_smul` and
`MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_ite_smul`, for the multilinear map
`x ↦ ∏ i, x i i` at the columns of `A`. The sum over permutations there is
`perm Aᵀ = perm A`.

## References

* D. G. Glynn, *The permanent of a square matrix*.
* U. Chabaud, A. Deshpande and S. Mehraban, *Quantum-inspired permanent identities*,
  arXiv:2208.00327v3, §5.1, equations (33)–(34), p. 9.
-/

public section

open Finset

namespace Matrix

variable {n : Type*} {R : Type*} [Fintype n]

section Summand

variable [CommMonoid R] [AddCommMonoid R] [Neg R]

/-- The Glynn summand of a square matrix `A` at the column signing `δ`: the product of the column
signs `ε (δ k)` times the product, over the rows `i`, of the signed row sums
`∑ j, ε (δ j) * A i j`, where `ε true = 1` and `ε false = -1`. -/
def glynnSummand (A : Matrix n n R) (δ : n → Bool) : R :=
  (∏ k, (if δ k then 1 else -1 : R)) * ∏ i, ∑ j, (if δ j then 1 else -1 : R) * A i j

/-- A Glynn summand is the product of the column signs times the product of the signed
row sums. -/
theorem glynnSummand_apply (A : Matrix n n R) (δ : n → Bool) :
    A.glynnSummand δ =
      (∏ k, (if δ k then 1 else -1 : R)) * ∏ i, ∑ j, (if δ j then 1 else -1 : R) * A i j :=
  (rfl)

end Summand

section Reversal

variable [CommSemiring R] [HasDistribNeg R]

/-- Over a commutative semiring with distributive negation, reversing every column sign leaves
the Glynn summand unchanged. -/
@[simp]
theorem glynnSummand_not (A : Matrix n n R) (δ : n → Bool) :
    A.glynnSummand (fun i ↦ !δ i) = A.glynnSummand δ := by
  have hsign (b : Bool) : (if !b then 1 else -1 : R) = -1 * if b then 1 else -1 := by
    cases b <;> simp
  -- Each index contributes one factor `-1` to the signs and one to the row sums.
  simp only [glynnSummand_apply, hsign, mul_assoc, ← mul_sum]
  rw [prod_mul_distrib, prod_mul_distrib, mul_mul_mul_comm, ← prod_mul_distrib]
  simp

/-- Over a commutative semiring with distributive negation, the all-negative and all-positive
signings give the same Glynn summand. -/
@[simp]
theorem glynnSummand_const_false (A : Matrix n n R) :
    A.glynnSummand (fun _ ↦ false) = A.glynnSummand (fun _ ↦ true) := by
  simpa only [Bool.not_true] using A.glynnSummand_not (fun _ ↦ true)

end Reversal

/-! ### Specializing signed polarization -/

section Polarization

variable [CommSemiring R]

-- The multilinear map is `x ↦ ∏ i, x i i`, and its arguments are the columns `i ↦ A i j`.
private theorem glynnSummand_eq_smul [Neg R] (A : Matrix n n R) (δ : n → Bool) :
    A.glynnSummand δ = (-1 : R) ^ #{k | δ k = false} •
      (MultilinearMap.mkPiAlgebra R n R).compLinearMap (fun i ↦ LinearMap.proj i)
        (fun _ ↦ ∑ j, (if δ j then 1 else -1 : R) • fun i ↦ A i j) := by
  simp only [glynnSummand_apply, prod_ite, prod_const, one_pow, one_mul, Bool.not_eq_true,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end Polarization

variable [DecidableEq n] [CommRing R]

/-- **Glynn's formula** with a fixed sign. Let `A` be a square matrix over a commutative ring and
`i₀` a column. Write `ε true = 1` and `ε false = -1`. Summing, over the sign vectors `δ` with
`δ i₀ = true`, the product of the signs `ε (δ k)` times the product over the rows `i` of the signed
row sums `∑ j, ε (δ j) * A i j` gives `2 ^ (Fintype.card n - 1)` times the permanent of `A`. -/
theorem permanent_glynn (A : Matrix n n R) (i₀ : n) :
    2 ^ (Fintype.card n - 1) * A.permanent =
      ∑ δ : n → Bool with δ i₀ = true, A.glynnSummand δ := by
  simp only [glynnSummand_eq_smul, permanent_eq_sum_perm_mkPiAlgebra]
  rw [MultilinearMap.sum_filter_neg_one_pow_card_smul_apply_sum_ite_smul, smul_eq_mul]

/-- **Glynn's formula** with all signs. Let `A` be a square matrix over a commutative ring. Write
`ε true = 1` and `ε false = -1`. Summing, over all sign vectors `δ`, the product of the signs
`ε (δ k)` times the product over the rows `i` of the signed row sums `∑ j, ε (δ j) * A i j` gives
`2 ^ Fintype.card n` times the permanent of `A`. For the empty matrix both sides are `1`. -/
theorem permanent_glynn_all (A : Matrix n n R) :
    2 ^ Fintype.card n * A.permanent = ∑ δ : n → Bool, A.glynnSummand δ := by
  simp only [glynnSummand_eq_smul, permanent_eq_sum_perm_mkPiAlgebra]
  rw [MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_ite_smul, smul_eq_mul]

end Matrix
