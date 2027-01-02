/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Plucker
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Analysis.ExteriorPower.Nonarchimedean
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Coordinates from a maximal minor

A pivot of maximal determinant gives an upper bound on lengths of linear combinations.

## References

These bounds control the sizes of frames in a family with centralizers.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Matrix
open TauCeti (plucker)
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

/-- A maximal minor gives coordinates with bounded inverse on the span. -/
theorem LinearIndependent.exists_minor_coordinates {K : Type*} [NormedField K]
    {v : Fin k → ι → K}
    (hv : LinearIndependent K v) :
    ∃ A : Matrix (Fin k) (Fin k) K, A.det ≠ 0 ∧ ‖A.det‖ = ‖plucker v‖ ∧
      ∀ x : Fin k → K, ‖Fintype.linearCombination K v x‖ ≤ (k : ℝ) * ‖A *ᵥ x‖ := by
  let B := Matrix.of v
  obtain ⟨e, hn, he, hb⟩ :=
    AbsoluteValue.exists_pivot_inv_mul_le_one (NormedField.toAbsoluteValue K) (x := B)
      (by simpa only [B, Matrix.row_of] using hv)
  let P := B.submatrix id e
  refine ⟨Pᵀ, by rwa [det_transpose], ?_, ?_⟩
  · rw [det_transpose, Pi.norm_def, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]
    simp only [coe_nnNorm]
    simpa only [P, B, Matrix.row_of, NormedField.toAbsoluteValue_apply] using he
  intro x
  have hx : Fintype.linearCombination K v x = x ᵥ* B := by
    rw [← Matrix.mulVec_transpose]
    simpa only [Matrix.col_transpose, B, Matrix.row_of, Algebra.algebraMap_self_apply] using
      Matrix.linearCombination_col_eq_mulVec Bᵀ x
  have hmul : P * (P⁻¹ * B) = B := P.mul_nonsing_inv_cancel_left B (isUnit_iff_ne_zero.mpr hn)
  have hnorm : ‖(P⁻¹ * B)ᵀ‖ ≤ k := by
    have h := Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le (A := (P⁻¹ * B)ᵀ)
      (c := 1) zero_le_one fun i j ↦ by
        simpa only [transpose_apply, NormedField.toAbsoluteValue_apply] using hb j i
    simpa only [Fintype.card_fin, mul_one] using h
  rw [hx, mulVec_transpose, ← hmul, ← vecMul_vecMul, ← mulVec_transpose]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
