/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.Exponential.Truncated
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Truncated exponentials of nilpotent matrices

For a square matrix `N` over an `RCLike` field, the finite series `Matrix.expSeries N ell z` is
`∑ m < ell, (z ^ m / m!) • N ^ m` (`Matrix.expSeries_eq_sum_div`). It is defined without any
hypothesis on `N`, so that it can be differentiated term by term. When `N ^ ell = 0` it is the
matrix exponential `exp (z • N)` (`Matrix.expSeries_eq_exp`) and satisfies the one-parameter
group law (`Matrix.expSeries_mul`).

## Main results

* `Matrix.expSeries_eq_exp`: under `N ^ ell = 0`, the truncation is `exp (z • N)`.
* `Matrix.expSeries_mul`: under `N ^ ell = 0`, `expSeries N ell z * expSeries N ell w =
  expSeries N ell (z + w)`.
-/

public section

noncomputable section

namespace Matrix

variable {K ι : Type*} [RCLike K] [Fintype ι] [DecidableEq ι]

/-- If `N ^ ell = 0`, the truncated exponential series of `N` is the matrix exponential. -/
theorem expSeries_eq_exp (N : Matrix ι ι K) (ell : ℕ) (z : K) (hN : N ^ ell = 0) :
    expSeries N ell z = NormedSpace.exp (z • N) := by
  rw [NormedSpace.exp_eq_sum_of_pow_eq_zero K (by rw [smul_pow, hN, smul_zero]),
    expSeries_eq_sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_pow, smul_smul, div_eq_inv_mul]

/-- If `N ^ ell = 0`, the truncated exponential series form a one-parameter group. -/
theorem expSeries_mul (N : Matrix ι ι K) (ell : ℕ) (z w : K) (hN : N ^ ell = 0) :
    expSeries N ell z * expSeries N ell w = expSeries N ell (z + w) := by
  rw [expSeries_eq_exp N ell z hN, expSeries_eq_exp N ell w hN,
    expSeries_eq_exp N ell (z + w) hN, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl N).smul_left z).smul_right w)]

end Matrix
