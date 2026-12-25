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

For a matrix over a topological field of characteristic zero, `Matrix.expSeries_eq_exp`
identifies the truncated series with the matrix exponential when the matrix is nilpotent.
-/

public section

noncomputable section

namespace Matrix

variable {K ι : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
  [Fintype ι] [DecidableEq ι]

/-- If `N ^ ell = 0`, the truncated exponential series of `N` is the matrix exponential. -/
theorem expSeries_eq_exp (N : Matrix ι ι K) (ell : ℕ) (z : K) (hN : N ^ ell = 0) :
    expSeries N ell z = NormedSpace.exp (z • N) := by
  rw [NormedSpace.exp_eq_sum_of_pow_eq_zero K (by rw [smul_pow, hN, smul_zero]),
    expSeries_eq_sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_pow, smul_smul, div_eq_inv_mul]

end Matrix
