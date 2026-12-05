/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Evaluation of the characteristic matrix

`Matrix.map_eval_charmatrix` shows that evaluating the characteristic matrix entrywise at
`t` gives `Matrix.scalar n t - M`. This is used to extract the adjugate in
`TauCeti.LinearAlgebra.Matrix.Charpoly.Adjugate`.

`Matrix.charpoly_eq_of_map_eq_conj`: two matrices whose images along an injective ring
homomorphism are conjugate have the same characteristic polynomial.

`Matrix.coeff_charpoly_eq_zero`: the coefficients of `det (X - A)` above the dimension vanish.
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

/-- The coefficients of `det (X - A)` above the dimension vanish. -/
theorem Matrix.coeff_charpoly_eq_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) {k : ℕ} (hk : Fintype.card ι < k) :
    A.charpoly.coeff k = 0 := by
  nontriviality R
  exact coeff_eq_zero_of_natDegree_lt ((Matrix.charpoly_natDegree_eq_dim A).trans_lt hk)
