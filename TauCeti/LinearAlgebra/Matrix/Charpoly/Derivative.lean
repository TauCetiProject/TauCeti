/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.PrincipalMinor
import TauCeti.RingTheory.Derivation.Determinant

/-!
# The derivative of a characteristic polynomial

Jacobi's formula `D (det A) = trace (adj A * D A)` for a derivation `D` (`Derivation.leibniz_det`),
applied to the polynomial derivative and the characteristic matrix `X • 1 - M` of a square
matrix `M`, whose entrywise derivative is the identity, gives `χ_M' = trace (adj (X • 1 - M))`
(`Matrix.derivative_charpoly_eq_trace_adjugate`). The diagonal entries of the adjugate are the
principal minors of order `n - 1`, so `χ_M'` is the sum over `v` of the characteristic polynomials
of the principal submatrices of `M` obtained by deleting the row and the column of `v`:
`χ_M' = ∑_v χ_{M[V∖v]}`. For the adjacency matrix of a graph this reads `χ_G' = ∑_v χ_{G - v}`.

At `X = 0` this expresses the coefficient of `X` in `χ_M` through the trace of the adjugate of `M`,
the sum of its principal minors of order `n - 1`, as Mathlib's `Matrix.det_eq_sign_charpoly_coeff`
expresses the constant coefficient through the determinant. When `det M = 0` and `χ_M` splits, the
trace of the adjugate is the product of the eigenvalues with one copy of `0` removed.

## Main results

* `Matrix.derivative_charpoly_eq_trace_adjugate`: `χ_M' = trace (adj (X • 1 - M))`.
* `Matrix.derivative_charpoly`: `χ_M' = ∑_v χ_{M[V∖v]}`.
* `Matrix.trace_adjugate_eq_sign_charpoly_coeff`: `trace (adj M) = (-1)^(n - 1) [X] χ_M`.
* `Matrix.trace_adjugate_eq_prod_roots_charpoly_of_splits`: for singular `M` with split
  characteristic polynomial, `trace (adj M)` is the product of the eigenvalues other than one `0`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 2.3.1, p. 35.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 2d, p. 11.

The statement of `Matrix.derivative_charpoly` is adapted from `ASGT.Matrix.derivative_charpoly`
in `ASGT/GraphPolynomials/Characteristic.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).
-/

public section

open Polynomial Finset

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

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
  have h : ⇑(derivative' : Derivation R R[X] R[X]) = derivative := funext derivative'_apply
  rw [charpoly, ← derivative'_apply, Derivation.leibniz_det, h, map_derivative_charmatrix,
    Matrix.mul_one]

/-- **The derivative of a characteristic polynomial.** For a square matrix `M` over a commutative
ring, `χ_M'` is the sum over the indices `v` of the characteristic polynomials of the principal
submatrices of `M` obtained by deleting row and column `v`. -/
theorem derivative_charpoly (M : Matrix n n R) :
    derivative M.charpoly =
      ∑ v : n, (M.submatrix (Subtype.val : {x // x ≠ v} → n) Subtype.val).charpoly := by
  rw [derivative_charpoly_eq_trace_adjugate, trace]
  exact sum_congr rfl fun v _ ↦ (charpoly_submatrix_ne M v).symm

/-- The trace of the adjugate of an `n × n` matrix, the sum of its principal minors of order
`n - 1`, is `(-1) ^ (n - 1)` times the coefficient of `X` in its characteristic polynomial. -/
theorem trace_adjugate_eq_sign_charpoly_coeff (M : Matrix n n R) :
    M.adjugate.trace = (-1) ^ (Fintype.card n - 1) * M.charpoly.coeff 1 := by
  -- The coefficient of `X` is the value at `0` of `χ_M' = ∑_v χ_{M[V∖v]}`.
  have h := congrArg (eval 0) (derivative_charpoly M)
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, eval_finsetSum] at h
  simp only [eval_charpoly_submatrix_ne, map_zero, zero_sub, ← neg_one_smul R M,
    adjugate_smul, Matrix.smul_apply, smul_eq_mul, ← mul_sum] at h
  have hc : M.charpoly.coeff 1 = (-1) ^ (Fintype.card n - 1) * M.adjugate.trace := by
    simpa [trace] using h
  rw [hc, ← mul_assoc, ← mul_pow]
  simp

/-- If a matrix over an integral domain has determinant `0` and its characteristic polynomial
splits, the trace of its adjugate is the product of its characteristic roots, counted with
algebraic multiplicity, with one copy of `0` removed. -/
theorem trace_adjugate_eq_prod_roots_charpoly_of_splits [IsDomain R] [DecidableEq R]
    {M : Matrix n n R} (hM : M.charpoly.Splits) (h0 : M.det = 0) :
    M.adjugate.trace = (M.charpoly.roots.erase 0).prod := by
  have hmem : (0 : R) ∈ M.charpoly.roots := by
    rw [mem_roots M.charpoly_monic.ne_zero, IsRoot.def, eval_charpoly]
    simp [det_neg, h0]
  have hcard : (M.charpoly.roots.erase 0).card = Fintype.card n - 1 := by
    rw [Multiset.card_erase_of_mem hmem, ← hM.natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
      Nat.pred_eq_sub_one]
  -- The coefficient of `X` is `χ_M'(0)`, the product of `0 - μ` over the remaining roots.
  have h := hM.eval_root_derivative M.charpoly_monic hmem
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at h
  simp only [zero_sub, Multiset.prod_map_neg, hcard] at h
  have hc : M.charpoly.coeff 1 =
      (-1) ^ (Fintype.card n - 1) * (M.charpoly.roots.erase 0).prod := by
    simpa using h
  rw [trace_adjugate_eq_sign_charpoly_coeff, hc, ← mul_assoc, ← mul_pow]
  simp

end Matrix
