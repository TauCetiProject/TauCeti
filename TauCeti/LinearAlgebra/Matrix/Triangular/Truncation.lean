/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Truncations of infinite lower triangular matrices

Matrices indexed by `ℕ` have no product in general, but if `M` is lower triangular then every entry
`∑_{j ≤ n} M n j * N j k` of the product of `M` with a matrix `N` is a finite sum. This file shows
that such products are compatible with truncation to the first `m` rows, where they become products
of finite matrices.

## Main results

* `Matrix.IsLowerTriangular.submatrix_val_eq_mul`: the first `m` rows of the product are the
  product of the upper left `m × m` block of `M` with the first `m` rows of `N`.

## References

* The argument is that of `COMB.PowerSeries.bellMatrix_subst`, for the truncated Bell matrices, in
  B. Braams, [lean-COMB](https://github.com/bjbraams/lean-COMB), `COMB/Bell/FaaDiBruno.lean`
  (commit `33abc96`).
-/

public section

namespace Matrix

open Finset

/-- If `M` is an infinite lower triangular matrix and `P` is its product with `N`, given by the
finite sums `P n k = ∑_{j ≤ n} M n j * N j k`, then the first `m` rows of `P` are the product of the
upper left `m × m` block of `M` with the first `m` rows of `N`. This is the counterpart for
matrices indexed by `ℕ` of restricting a product of finite matrices to a lower set of rows. -/
theorem IsLowerTriangular.submatrix_val_eq_mul {R μ ν : Type*} [NonUnitalNonAssocSemiring R]
    {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular) {N P : Matrix ℕ ν R}
    (hP : ∀ n k, P n k = ∑ j ∈ range (n + 1), M n j * N j k) (m : ℕ) (f : μ → ν) :
    P.submatrix (Fin.val : Fin m → ℕ) f =
      M.submatrix (Fin.val : Fin m → ℕ) (Fin.val : Fin m → ℕ) *
        N.submatrix (Fin.val : Fin m → ℕ) f := by
  ext i k
  simp only [Matrix.mul_apply, submatrix_apply, hP]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ M i j * N j (f k)) m]
  refine sum_subset (range_subset_range.mpr i.isLt) fun j _ hj ↦ ?_
  rw [hM (by simpa using hj), zero_mul]

end Matrix
