/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The derivative of a characteristic polynomial

For a square matrix `M` over a commutative ring, the derivative of the characteristic polynomial
is the sum of the characteristic polynomials of the principal submatrices of order `n - 1`:
`χ_M' = ∑_v χ_{M[V∖v]}`.

## Main results

* `Matrix.derivative_charpoly`: `χ_M' = ∑_v χ_{M[V∖v]}`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 2.3.1, p. 35.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 2d, p. 11.

The proof is adapted from `ASGT.Matrix.derivative_charpoly` in
`ASGT/GraphPolynomials/Characteristic.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **The derivative of a characteristic polynomial.** For a square matrix `M` over a commutative
ring, `χ_M'` is the sum over the indices `v` of the characteristic polynomials of the principal
submatrices of `M` obtained by deleting row and column `v`. -/
theorem derivative_charpoly (M : Matrix n n R) :
    derivative M.charpoly =
      ∑ v : n, (M.submatrix (Subtype.val : {x // x ≠ v} → n) Subtype.val).charpoly := by
  let A := M.charmatrix
  have hder (i j : n) : derivative (A i j) = if i = j then 1 else 0 := by
    rcases eq_or_ne i j with rfl | hne
    · simp [A, charmatrix_apply_eq]
    · simp [A, hne]
  -- Leibniz: the derivative of the determinant replaces one column by its derivative.
  have hdet : derivative A.det = ∑ i : n, (A.updateCol i fun j ↦ derivative (A j i)).det := by
    simp only [det_apply', derivative_sum, derivative_intCast_mul, derivative_prod_finset,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateCol_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [updateCol_ne (Finset.ne_of_mem_erase hj)]
  rw [charpoly, hdet]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let B := A.updateCol i fun j ↦ derivative (A j i)
  have hzero (x : n) (hx : x ≠ i) (y : n) (hy : y = i) : B x y = 0 := by
    subst y
    simp [B, hder, hx]
  have hone : B.toBlock (· = i) (· = i) = 1 := by
    ext x y : 1
    obtain rfl : x = y := Subtype.ext (x.property.trans y.property.symm)
    simp [B, x.property, hder]
  have hblock : B.toBlock (· ≠ i) (· ≠ i) =
      (M.submatrix (Subtype.val : {x // x ≠ i} → n) Subtype.val).charmatrix := by
    ext x y : 1
    rw [toBlock_apply]
    dsimp only [B]
    rw [updateCol_ne y.property]
    rcases eq_or_ne x y with rfl | hne
    · simp [A, charmatrix_apply_eq]
    · simp [A, charmatrix_apply_ne _ _ _ (Subtype.coe_ne_coe.mpr hne),
        charmatrix_apply_ne _ _ _ hne]
  -- `twoBlockTriangular_det` uses the `Subtype.fintype` instance on the block `{x // x = i}`
  let : Fintype {x : n // x = i} := Subtype.fintype _
  rw [B.twoBlockTriangular_det (· = i) hzero, hone, det_one, one_mul, hblock, charpoly]

end Matrix
