/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.Polynomial.LinearFactor

/-!
# Evaluation of the characteristic matrix

`Matrix.map_eval_charmatrix` shows that evaluating the characteristic matrix entrywise at
`t` gives `Matrix.scalar n t - M`. This is used to extract the adjugate in
`TauCeti.LinearAlgebra.Matrix.Charpoly.Adjugate`.

`Matrix.charpoly_eq_of_map_eq_conj`: two matrices whose images along an injective ring
homomorphism are conjugate have the same characteristic polynomial.

`Matrix.charmatrix_mul_charmatrix_eq_iff`: two products `(z I - S) (z I - T)` and
`(z I - S') (z I - T')` of monic linear matrix factors agree if and only if `S + T = S' + T'` and
`S * T = S' * T'`.

`Matrix.not_isUnit_charpoly`: the characteristic polynomial of a square matrix with nonempty
index type over a nontrivial commutative ring is not a unit.

`Matrix.coeff_charpoly_eq_zero_of_card_lt`: the coefficients of `det (X - A)` above the dimension
vanish.

`Matrix.trace_eq_add_of_charpoly_eq_X_sub_C_mul_X_sub_C`: a square matrix whose characteristic
polynomial is `(X - a) (X - b)` has trace `a + b`.
-/

public section

open Polynomial

/-- Evaluating each entry of the characteristic matrix at `t` gives `t • 1 - M`. -/
@[simp]
theorem Matrix.map_eval_charmatrix {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (t : R) :
    M.charmatrix.map (eval t) = Matrix.scalar n t - M := by
  simpa only [Matrix.matPolyEquiv_charmatrix, eval_sub, eval_X, eval_C] using
    (matPolyEquiv_eval_eq_map M.charmatrix t).symm

/-- Two matrices whose images along an injective ring homomorphism `f` are conjugate by a unit
have the same characteristic polynomial; for instance two matrices over a domain that are
conjugate over its fraction field. -/
theorem Matrix.charpoly_eq_of_map_eq_conj {R K n : Type*} [CommRing R] [CommRing K] [Fintype n]
    [DecidableEq n] {f : R →+* K} (hf : Function.Injective f) {A B : Matrix n n R}
    {P : (Matrix n n K)ˣ} (h : A.map f = P * B.map f * P⁻¹) : A.charpoly = B.charpoly := by
  refine Polynomial.map_injective f hf ?_
  rw [← charpoly_map, ← charpoly_map, h, coe_units_inv, charpoly_units_conj]

/-- Two products of monic linear matrix factors agree if and only if the sums and the products
of their constant terms agree. -/
theorem Matrix.charmatrix_mul_charmatrix_eq_iff {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {S T S' T' : Matrix n n R} :
    charmatrix S * charmatrix T = charmatrix S' * charmatrix T' ↔
      S + T = S' + T' ∧ S * T = S' * T' := by
  rw [← matPolyEquiv.injective.eq_iff, map_mul, map_mul, matPolyEquiv_charmatrix,
    matPolyEquiv_charmatrix, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix,
    X_sub_C_mul_X_sub_C_eq_iff]

/-- The characteristic polynomial of a square matrix with nonempty index type over a nontrivial
commutative ring is not a unit. -/
theorem Matrix.not_isUnit_charpoly {R n : Type*} [CommRing R] [Nontrivial R] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix n n R) : ¬ IsUnit A.charpoly := by
  intro h
  have hdeg := congrArg natDegree (A.charpoly_monic.isUnit_iff.mp h)
  rw [charpoly_natDegree_eq_dim, natDegree_one] at hdeg
  exact Fintype.card_ne_zero hdeg

/-- The coefficients of `det (X - A)` above the dimension vanish. -/
theorem Matrix.coeff_charpoly_eq_zero_of_card_lt {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) {k : ℕ} (hk : Fintype.card ι < k) :
    A.charpoly.coeff k = 0 := by
  nontriviality R
  exact coeff_eq_zero_of_natDegree_lt ((Matrix.charpoly_natDegree_eq_dim A).trans_lt hk)

/-- If the characteristic polynomial of a square matrix is `(X - a) (X - b)`, then its trace is
`a + b`. -/
theorem Matrix.trace_eq_add_of_charpoly_eq_X_sub_C_mul_X_sub_C {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R} {a b : R}
    (h : M.charpoly = (X - C a) * (X - C b)) : M.trace = a + b := by
  have h2 := multiset_prod_X_sub_C_nextCoeff ({a, b} : Multiset R)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
    Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton] at h2
  rw [trace_eq_neg_charpoly_nextCoeff, h, h2, neg_neg]
