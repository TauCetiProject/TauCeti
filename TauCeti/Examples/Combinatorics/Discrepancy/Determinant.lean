/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Discrepancy.Determinant

/-!
# Sharpness and empty cases of the discrepancy volume bound

A scalar matrix and every nonempty identity matrix attain the volume lower bound for linear
discrepancy. The empty matrix shows why the reciprocal-dimension form of both determinant
bounds requires positive dimension, while the power form still holds.
-/

open Finset Matrix

namespace TauCeti

-- Every scalar, including zero and negative scalars, attains the bound.
example (a : ℝ) : (Matrix.of fun _ _ : Fin 1 ↦ a).linearDiscrepancy = |a| := by
  apply le_antisymm
  · refine Matrix.linearDiscrepancy_le_of_forall _ (abs_nonneg a) fun w ↦ ?_
    let x : Fin 1 → ℤˣ := fun j ↦ if 0 ≤ (w j : ℝ) then 1 else -1
    refine ⟨x, fun i ↦ ?_⟩
    have hw₀ := (w 0).property.1
    have hw₁ := (w 0).property.2
    simp only [Fin.sum_univ_one, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg a) ?_
    dsimp [x]
    split_ifs with h <;> simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    all_goals rw [abs_le]; constructor <;> linarith
  · simpa using (Matrix.of fun _ _ : Fin 1 ↦ a).abs_det_rpow_le_linearDiscrepancy

-- The constant one in the volume bound cannot be increased, in any positive dimension.
example (n : ℕ) [NeZero n] : (1 : Matrix (Fin n) (Fin n) ℝ).linearDiscrepancy = 1 := by
  apply le_antisymm
  · refine Matrix.linearDiscrepancy_le_of_forall _ (by norm_num) fun w ↦ ?_
    let x : Fin n → ℤˣ := fun j ↦ if 0 ≤ (w j : ℝ) then 1 else -1
    refine ⟨x, fun i ↦ ?_⟩
    have hw₀ := (w i).property.1
    have hw₁ := (w i).property.2
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
    dsimp [x]
    split_ifs with h <;> simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    all_goals rw [abs_le]; constructor <;> linarith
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

end TauCeti
