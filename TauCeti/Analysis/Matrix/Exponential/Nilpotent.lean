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
import TauCeti.Analysis.Matrix.Exponential.Diagonal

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


/-- The exponential of a scalar matrix plus a nilpotent matrix has a finite expansion. -/
theorem exp_smul_scalar_add_of_pow_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℂ) (N : Matrix ι ι ℂ) (ell : ℕ) (z : ℂ) (hN : N ^ ell = 0) :
    NormedSpace.exp (z • (scalar ι β + N)) = Complex.exp (β * z) • expSeries N ell z := by
  have hscalar : z • scalar ι β = scalar ι (z * β) := by
    simp only [scalar_apply, ← diagonal_smul, Pi.smul_def, smul_eq_mul]
  rw [smul_add, exp_add_of_commute _ _
      (((scalar_commute β (fun r ↦ Commute.all _ r) N).smul_left z).smul_right z),
    hscalar, exp_scalar, ← Complex.exp_eq_exp_ℂ, ← expSeries_eq_exp N ell z hN,
    smul_mul_assoc, one_mul, mul_comm]

end Matrix
