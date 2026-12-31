/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Computing the reversed characteristic polynomial one column at a time

Write `P = adj (1 - X A)` and `c = det (1 - X A)`. Deleting row and column `j` gives a smaller
matrix with reversed characteristic polynomial `P j j`. Thus, given the answer for the smaller
matrix, we know one entry of every coefficient of column `j` of `P`.

The coefficient recurrence for `P` determines the other entries of that column and the next
coefficient of `c` by a single matrix-vector product and a subtraction. This permits a
division-free computation of the determinant even over rings with zero divisors.
-/

public section

open Polynomial

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The reversed characteristic polynomial after deleting row and column `j` is the
`j`-th diagonal entry of the adjugate of `1 - X A`. -/
theorem charpolyRev_submatrix_ne (A : Matrix ι ι R) (j : ι) :
    (A.submatrix ((↑) : {i // i ≠ j} → ι) (↑)).charpolyRev =
      (1 - (X : R[X]) • A.map C).adjugate j j := by
  rw [adjugate_apply_self_eq_det_submatrix, charpolyRev]
  simp only [submatrix_sub, Pi.sub_apply, submatrix_one _ Subtype.val_injective,
    submatrix_smul, Pi.smul_apply, submatrix_map]

/-- In each column of the adjugate of `1 - X A`, multiplying the degree-`k` coefficient
by `A` gives the next coefficient up to a correction on the diagonal. -/
theorem coeff_adjugate_one_sub_X_smul_succ_apply (A : Matrix ι ι R) (k : ℕ) (i j : ι) :
    ((1 - (X : R[X]) • A.map C).adjugate i j).coeff (k + 1) =
      (if i = j then A.charpolyRev.coeff (k + 1) else 0) +
        ∑ t, A i t * ((1 - (X : R[X]) • A.map C).adjugate t j).coeff k := by
  simp only [coeff_adjugate_one_sub_X_smul_apply, TauCeti.sum_range_succ_smul_pow_sub,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Matrix.mul_apply]

end Matrix
