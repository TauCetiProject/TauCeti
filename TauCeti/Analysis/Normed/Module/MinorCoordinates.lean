/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Plucker
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.ExteriorPower.Nonarchimedean
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Coordinates from a maximal minor

A pivot of maximal determinant gives an upper bound on lengths of linear combinations.

## References

These bounds control the sizes of frames in a commuting family.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Matrix
open TauCeti (plucker plucker_ne_zero_iff)
open scoped Matrix.Norms.Elementwise

namespace TauCeti.Polynomial

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

/-- A selection of coordinates can repeat or reorder columns. In either case
the determinant is bounded by the maximum over increasing selections. -/
theorem norm_selected_det_le (v : Fin k → ι → ℝ) (r : Fin k → ι) :
    ‖(Matrix.of fun i j ↦ v j (r i)).det‖ ≤ ‖plucker v‖ := by
  rw [← Matrix.det_transpose]
  have h := AbsoluteValue.det_submatrix_le_iSup_plucker AbsoluteValue.abs (Matrix.of v) r
  exact h.trans (Real.iSup_le (fun s ↦ (Real.norm_eq_abs _).symm.trans_le
    (norm_le_pi_norm (plucker v) s)) (norm_nonneg _))

/-- A maximal minor gives coordinates with bounded inverse on the span. -/
theorem exists_minor_coordinates {v : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, A.det ≠ 0 ∧ |A.det| = ‖plucker v‖ ∧
      ∀ x : Fin k → ℝ, ‖Fintype.linearCombination ℝ v x‖ ≤ (k : ℝ) * ‖A *ᵥ x‖ := by
  let B := Matrix.of v
  obtain ⟨e, hn, he, hb⟩ :=
    AbsoluteValue.exists_pivot_inv_mul_le_one AbsoluteValue.abs (x := B) hv
  let P := B.submatrix id e
  refine ⟨Pᵀ, by rwa [det_transpose], ?_, ?_⟩
  · rw [det_transpose]
    apply le_antisymm
    · exact he.le.trans (Real.iSup_le (fun s ↦ (Real.norm_eq_abs _).symm.trans_le
        (norm_le_pi_norm (plucker v) s)) (norm_nonneg _))
    · rw [show |P.det| = ⨆ s, |plucker v s| from he]
      have hp := (plucker_ne_zero_iff v).mpr hv
      have : Nonempty (Set.powersetCard ι k) := ⟨(Function.ne_iff.mp hp).choose⟩
      obtain ⟨s, hs⟩ := Pi.exists_norm_apply_eq_norm (plucker v)
      rw [← hs, Real.norm_eq_abs]
      exact Finite.le_ciSup_of_le s le_rfl
  intro x
  have hx : Fintype.linearCombination ℝ v x = x ᵥ* B := by
    ext i
    simp [Fintype.linearCombination_apply, vecMul, dotProduct, B]
  have hmul : P * (P⁻¹ * B) = B := P.mul_nonsing_inv_cancel_left B (isUnit_iff_ne_zero.mpr hn)
  rw [hx, mulVec_transpose, ← hmul, ← vecMul_vecMul]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [vecMul, dotProduct]
  apply (norm_sum_le _ _).trans
  rw [show (k : ℝ) * ‖x ᵥ* P‖ = ∑ _ : Fin k, ‖x ᵥ* P‖ by simp]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((Real.norm_eq_abs _).trans_le
    (hb j i))).trans (norm_le_pi_norm _ _)

end TauCeti.Polynomial
