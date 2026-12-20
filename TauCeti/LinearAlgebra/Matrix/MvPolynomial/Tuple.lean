/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.Data.Matrix.Basic

/-!
# Coordinate matrices for tuples of square matrices

Each slot of a tuple gives a matrix of variables. Evaluating at the flattened tuple
recovers the matrix in that slot.
-/

public section

namespace TauCeti

/-- The matrix of indeterminates in the k-th slot of a tuple of square matrices. -/
noncomputable def coordMatrix (d : ℕ) (n R : Type*) [CommSemiring R] (k : Fin d) :
    Matrix n n (MvPolynomial (Fin d × n × n) R) :=
  (Matrix.mvPolynomialX n n R).map (MvPolynomial.rename (Prod.mk k))

@[simp] theorem coordMatrix_apply {d : ℕ} {n R : Type*} [CommSemiring R]
    (k : Fin d) (a b : n) : coordMatrix d n R k a b = MvPolynomial.X (k, a, b) := by
  simp only [coordMatrix, Matrix.map_apply, Matrix.mvPolynomialX_apply, MvPolynomial.rename_X]

@[simp] theorem map_eval_coordMatrix {d : ℕ} {n R : Type*} [CommSemiring R]
    (X : Fin d → Matrix n n R) (k : Fin d) :
    (coordMatrix d n R k).map (MvPolynomial.eval (matrixTupleCoords d n R X)) = X k := by
  ext a b
  simp only [coordMatrix, Matrix.map_apply, MvPolynomial.eval_rename_prod_mk,
    Matrix.mvPolynomialX_apply, MvPolynomial.eval_X, matrixTupleCoords_apply]

end TauCeti
