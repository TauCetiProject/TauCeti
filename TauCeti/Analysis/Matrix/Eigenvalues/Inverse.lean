/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Inverse bounds from a lower eigenvalue bound

For a Hermitian matrix with eigenvalues bounded below by `c > 0`, the Euclidean operator
norm of the inverse is at most `1 / c`. Each absolute row sum of the inverse is then at most
`√n / c` in dimension `n`. For a Gram matrix these estimates control, respectively, noise
amplification and the coordinatewise effect of a bounded penalty subgradient in regression.

The spectral estimate uses `Matrix.IsHermitian.l2_opNorm_inv_sub_smul_one` at zero and the
row bound uses Mathlib's `Matrix.linfty_opNorm_le_sqrt_card_mul_l2_opNorm`.
-/

public section

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- A Hermitian matrix with a positive lower bound on its eigenvalues is positive definite. -/
theorem posDef_of_le_eigenvalues (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hle : ∀ i, c ≤ hA.eigenvalues i) : A.PosDef :=
  hA.posDef_iff_eigenvalues_pos.mpr fun i ↦ hc.trans_le (hle i)

/-- A positive lower bound for all eigenvalues bounds the Euclidean operator norm of the
inverse by its reciprocal. -/
theorem l2_opNorm_inv_le_of_le_eigenvalues₀ (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hmin : ∀ i, c ≤ hA.eigenvalues₀ i) : ‖A⁻¹‖ ≤ c⁻¹ := by
  have hle (j : n) : c ≤ hA.eigenvalues j := by
    rw [← hA.eigenvalues₀_equivOfCardEq_symm]
    exact hmin _
  have hpos := hA.posDef_of_le_eigenvalues hc hle
  have hz := (spectrum.zero_notMem_iff 𝕜).mpr hpos.isUnit
  have hnorm := hA.l2_opNorm_inv_sub_smul_one hz
  simp only [zero_smul, sub_zero] at hnorm
  rw [hnorm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (hc.trans_le (hle j))]
  exact inv_anti₀ hc (hle j)

/-- Every absolute row sum of the inverse of a Hermitian matrix with eigenvalues at least
`c > 0` is at most `√n / c`, where `n` is the matrix size. -/
theorem sum_norm_inv_apply_le (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hmin : ∀ i, c ≤ hA.eigenvalues₀ i) (i : n) :
    ∑ j, ‖A⁻¹ i j‖ ≤ √(Fintype.card n) / c := by
  refine (A⁻¹.sum_norm_le_linfty_opNorm i).trans <|
    A⁻¹.linfty_opNorm_le_sqrt_card_mul_l2_opNorm.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hA.l2_opNorm_inv_le_of_le_eigenvalues₀ hc hmin)
    (Real.sqrt_nonneg _)

end Matrix.IsHermitian
