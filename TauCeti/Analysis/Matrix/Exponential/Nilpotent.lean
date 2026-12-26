/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Exponential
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
  let : Algebra ℚ K := Algebra.compHom K (algebraMap ℚ K)
  have hpow : (z • N) ^ ell = 0 := by rw [smul_pow, hN, smul_zero]
  have hseries : expSeries N ell z = IsNilpotent.exp (z • N) := by
    simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using
      expSeries_eq_isNilpotent_exp N ell z hN
  exact hseries.trans (IsNilpotent.normedSpace_exp_eq_exp ⟨ell, hpow⟩).symm


end Matrix
