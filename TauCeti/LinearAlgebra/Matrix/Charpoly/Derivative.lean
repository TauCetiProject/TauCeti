/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The derivative of a characteristic polynomial

For a square matrix `A` whose entries are polynomials over a commutative ring, differentiating the
Leibniz expansion of `det A` term by term gives Jacobi's formula
`(det A)' = trace (adj A * A')`, where `A'` differentiates every entry (`Matrix.derivative_det`).

Applied to the characteristic matrix `X • 1 - M` of a square matrix `M`, whose entrywise derivative
is the identity, this gives `χ_M' = trace (adj (X • 1 - M))`
(`Matrix.derivative_charpoly_eq_trace_adjugate`). The diagonal entries of the adjugate are the
principal minors of order `n - 1`, so `χ_M'` is the sum over `v` of the characteristic polynomials
of the principal submatrices of `M` obtained by deleting the row and the column of `v`:
`χ_M' = ∑_v χ_{M[V∖v]}`. For the adjacency matrix of a graph this reads `χ_G' = ∑_v χ_{G - v}`.

## Main results

* `Matrix.derivative_det`: Jacobi's formula `(det A)' = trace (adj A * A')` over a polynomial ring.
* `Matrix.derivative_charpoly_eq_trace_adjugate`: `χ_M' = trace (adj (X • 1 - M))`.
* `Matrix.derivative_charpoly`: `χ_M' = ∑_v χ_{M[V∖v]}`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 2.3.1, p. 35.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 2d, p. 11.

A proof of `Matrix.derivative_charpoly` that differentiates the Leibniz expansion of the
characteristic polynomial directly and splits off a one-by-one block is
`ASGT.Matrix.derivative_charpoly` in `ASGT/GraphPolynomials/Characteristic.lean` of the project
`lean-ASGT` (https://github.com/bjbraams/lean-ASGT).
-/

public section

open Polynomial Finset

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Jacobi's formula over a polynomial ring.** The derivative of the determinant of a square
matrix `A` of polynomials is `trace (adj A * A')`, where `A'` differentiates every entry of `A`. -/
theorem derivative_det (A : Matrix n n R[X]) :
    derivative A.det = (adjugate A * A.map derivative).trace := by
  rw [← sum_det_updateCol_eq_trace_adjugate_mul, det_apply', map_sum]
  simp_rw [det_apply' (updateCol A _ _), sum_comm (γ := n), ← mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [derivative_intCast_mul, derivative_prod_finset]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  -- In the `j`-th term only the factor from column `j` is differentiated.
  rw [← prod_erase_mul _ _ (mem_univ j), updateCol_self, map_apply]
  congr 1
  exact prod_congr rfl fun i hi ↦ by rw [updateCol_ne (ne_of_mem_erase hi)]

/-- The entrywise derivative of the characteristic matrix is the identity matrix. -/
@[simp]
theorem map_derivative_charmatrix (M : Matrix n n R) : M.charmatrix.map derivative = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [charmatrix_apply_eq]
  · simp [charmatrix_apply_ne _ _ _ h, one_apply_ne h]

/-- The derivative of the characteristic polynomial of `M` is the trace of the adjugate of the
characteristic matrix `X • 1 - M`. -/
theorem derivative_charpoly_eq_trace_adjugate (M : Matrix n n R) :
    derivative M.charpoly = M.charmatrix.adjugate.trace := by
  rw [charpoly, derivative_det, map_derivative_charmatrix, Matrix.mul_one]

/-- **The derivative of a characteristic polynomial.** For a square matrix `M` over a commutative
ring, `χ_M'` is the sum over the indices `v` of the characteristic polynomials of the principal
submatrices of `M` obtained by deleting row and column `v`. -/
theorem derivative_charpoly (M : Matrix n n R) :
    derivative M.charpoly =
      ∑ v : n, (M.submatrix (Subtype.val : {x // x ≠ v} → n) Subtype.val).charpoly := by
  rw [derivative_charpoly_eq_trace_adjugate, trace]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [diag_apply, adjugate_apply_self_eq_det_submatrix, charpoly,
    charmatrix_submatrix _ Subtype.val_injective]

end Matrix
