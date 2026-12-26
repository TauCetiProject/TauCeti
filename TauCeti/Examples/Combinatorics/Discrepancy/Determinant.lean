/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.Determinant
public import TauCeti.Combinatorics.Discrepancy.SetSystem

/-!
# Sharpness and empty cases of the discrepancy volume bound

A scalar matrix and every nonempty identity matrix attain the volume lower bound for linear
discrepancy. The empty matrix shows why the reciprocal-dimension form of both determinant
bounds requires positive dimension, while the power form still holds.

The matrix with rows `(1, 1)` and `(1, -1)` has discrepancy and hereditary discrepancy `2`, whereas
the determinant bound for it is `√2 / 2`. For a family of sets, the determinant bound applies to the
incidence matrix.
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

/-- The matrix with rows `(1, 1)` and `(1, -1)` has discrepancy `2`. -/
theorem discrepancy_two_by_two : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).discrepancy = 2 := by
  refine le_antisymm ((Matrix.discrepancy_le_iff _ zero_le_two).2 ⟨1, fun i ↦ ?_⟩)
    ((Matrix.le_discrepancy_iff _).2 fun x ↦ ?_)
  · fin_cases i <;> norm_num
  · -- For two signs, one of the sum and the difference is `±2`.
    rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x 1) with h1 | h1 <;> norm_num [Fin.exists_fin_two, h0, h1]

example : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).hereditaryDiscrepancy = 2 := by
  refine le_antisymm (Matrix.hereditaryDiscrepancy_le_of_forall _ zero_le_two fun J ↦
    ⟨1, fun i ↦ ?_⟩) (discrepancy_two_by_two.symm.trans_le
      (Matrix.discrepancy_le_hereditaryDiscrepancy _))
  -- Every entry is `±1`, so a sum over `J` is at most the size of `J`.
  calc _ ≤ ∑ _j ∈ J, (1 : ℝ) := (abs_sum_le_sum_abs _ _).trans_eq
        (sum_congr rfl (Fin.forall_fin_two.2 (by fin_cases i <;> simp)))
    _ ≤ 2 := by simpa using card_le_univ J

example : 2 ≤ (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).linearDiscrepancy :=
  discrepancy_two_by_two.symm.trans_le (Matrix.discrepancy_le_linearDiscrepancy _)

-- The determinant bound for this matrix is `√2 / 2`.
example : |(!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).det| ^ ((Fintype.card (Fin 2) : ℝ)⁻¹) / 2 =
    √2 / 2 := by
  norm_num [Matrix.det_fin_two, Real.sqrt_eq_rpow]

-- The determinant bound for a family of sets, through its incidence matrix.
example {ι V : Type*} [Finite ι] [Finite V] [DecidableEq V] (S : ι → Finset V) {k : ℕ} [NeZero k]
    (f : Fin k → ι) (g : Fin k → V) :
    |(Matrix.of fun a b ↦ if g b ∈ S (f a) then (1 : ℝ) else 0).det| ^ ((k : ℝ)⁻¹) / 2 ≤
      (incidenceMatrix S).hereditaryDiscrepancy := by
  have h := (incidenceMatrix S).abs_det_submatrix_rpow_div_two_le_hereditaryDiscrepancy f g
  rw [Fintype.card_fin] at h
  convert h using 6
  ext a b
  simp

end TauCeti.DiscrepancyDeterminantChecks

end
