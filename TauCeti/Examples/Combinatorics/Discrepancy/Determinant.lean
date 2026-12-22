/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.Determinant

/-!
# Sharpness and empty cases of the discrepancy volume bound

A scalar matrix and every nonempty identity matrix attain the volume lower bound for linear
discrepancy. The empty matrix shows why the reciprocal-dimension form of both determinant
bounds requires positive dimension, while the power form still holds.
-/

open Finset Matrix

public section

namespace TauCeti.DiscrepancyDeterminantChecks

/-- Every number in `[-1, 1]` is within one of a sign. -/
theorem exists_sign_abs_sub_le_one (t : Set.Icc (-1 : ℝ) 1) :
    ∃ s : ℤˣ, |((s : ℤ) : ℝ) - t| ≤ 1 := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  by_cases ht : 0 ≤ (t : ℝ)
  · exact ⟨1, by rw [abs_le]; constructor <;> simp <;> linarith⟩
  · exact ⟨-1, by rw [abs_le]; constructor <;> simp <;> linarith⟩

-- Every scalar, including zero and negative scalars, attains the bound.
example (a : ℝ) : (Matrix.of fun _ _ : Fin 1 ↦ a).linearDiscrepancy = |a| := by
  apply le_antisymm
  · refine Matrix.linearDiscrepancy_le_of_forall _ (abs_nonneg a) fun w ↦ ?_
    choose x hx using fun j ↦ exists_sign_abs_sub_le_one (w j)
    refine ⟨x, fun i ↦ ?_⟩
    simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg a) (hx 0)
  · simpa using (Matrix.of fun _ _ : Fin 1 ↦ a).abs_det_rpow_le_linearDiscrepancy

-- The constant one in the volume bound cannot be increased, in any positive dimension.
example (n : ℕ) [NeZero n] : (1 : Matrix (Fin n) (Fin n) ℝ).linearDiscrepancy = 1 := by
  apply le_antisymm
  · refine Matrix.linearDiscrepancy_le_of_forall _ (by norm_num) fun w ↦ ?_
    choose x hx using fun j ↦ exists_sign_abs_sub_le_one (w j)
    exact ⟨x, fun i ↦ by simpa [Matrix.one_apply] using hx i⟩
  · simpa using (1 : Matrix (Fin n) (Fin n) ℝ).abs_det_rpow_le_linearDiscrepancy

-- At dimension zero the power form is valid, whereas the root form would say 1 ≤ 0.
example : |(1 : Matrix (Fin 0) (Fin 0) ℝ).det| ≤
    (1 : Matrix (Fin 0) (Fin 0) ℝ).linearDiscrepancy ^ Fintype.card (Fin 0) :=
  Matrix.abs_det_le_linearDiscrepancy_pow_card _

example : ¬ |(1 : Matrix (Fin 0) (Fin 0) ℝ).det| ^
    ((Fintype.card (Fin 0) : ℝ)⁻¹) ≤ (1 : Matrix (Fin 0) (Fin 0) ℝ).linearDiscrepancy := by
  norm_num

example : ¬ |((0 : Matrix (Fin 0) (Fin 0) ℝ).submatrix id id).det| ^
    ((Fintype.card (Fin 0) : ℝ)⁻¹) / 2 ≤
      (0 : Matrix (Fin 0) (Fin 0) ℝ).hereditaryDiscrepancy := by
  norm_num

end TauCeti.DiscrepancyDeterminantChecks

end
