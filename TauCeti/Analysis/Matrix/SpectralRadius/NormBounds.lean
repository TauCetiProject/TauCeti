/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Operator norm bounds on the spectral radius of a real matrix

The complex spectral radius of a real square matrix is bounded by both its real `ℓ²`
and `ℓ∞` operator norms, as stated in `Matrix.spectralRadius_map_le_l2_opNorm` and
`Matrix.spectralRadius_map_le_linfty_opNorm`, respectively. In particular, either norm
being less than one implies that the spectral radius is less than one, a standard
criterion for convergence of matrix powers to zero.

See Horn and Johnson, *Matrix Analysis*, Theorem 5.6.9.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n]

open scoped Matrix.Norms.L2Operator in
variable [DecidableEq n] in
/-- The complex spectral radius of a real square matrix `A` is bounded by its real
`ℓ²` operator norm. -/
theorem spectralRadius_map_le_l2_opNorm (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≤ ‖A‖ₑ := by
  have hnorm : ‖A.map (algebraMap ℝ ℂ)‖ₑ = ‖A‖ₑ := by
    rw [Complex.coe_algebraMap]
    exact eNorm_eq_iff_norm_eq.mpr (l2_opNorm_map_ofReal A)
  exact (spectralRadius_le_eNorm ℂ (A.map (algebraMap ℝ ℂ))).trans_eq hnorm

open scoped Matrix.Norms.Operator in
/-- The complex spectral radius of a real square matrix `A` is bounded by its real maximum
absolute row sum (the `ℓ∞` operator norm). -/
theorem spectralRadius_map_le_linfty_opNorm (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≤ ‖A‖ₑ := by
  have hnorm : ‖A.map (algebraMap ℝ ℂ)‖ₑ = ‖A‖ₑ := by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_inj]
    simp only [linfty_opNNNorm_def, map_apply, nnNorm_algebraMap']
  exact (spectralRadius_le_eNorm ℂ (A.map (algebraMap ℝ ℂ))).trans_eq hnorm

end Matrix
