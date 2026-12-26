/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv

/-!
# Upper bounds with arbitrarily small errors

An extended nonnegative real bound holding up to `K * δ` for every positive `δ` holds
without error when `K` is finite. This transfers estimates on approximating functions to
limits without changing their constants.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- An upper bound holding up to `K * δ` for every nonzero `δ` holds without error,
provided `K` is finite. Neither side of the estimate needs to be finite. -/
theorem le_of_forall_ne_zero_le_add_mul {a b K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → a ≤ b + K * δ) : a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt hK (ENNReal.coe_pos.2 hε).ne'
  exact (h δ hδ.ne').trans (add_le_add le_rfl (by rw [mul_comm]; exact hδε.le))

/-- A lower bound with a loss of `δ` on the left and a linear error on the right
holds without either error if it holds for every positive finite `δ`. -/
theorem mul_le_mul_of_forall_sub_mul_le {B G T S N : ℝ≥0∞}
    (hG : G ≠ ∞) (hT : T ≠ ∞) (hN : N ≠ ∞)
    (h : ∀ δ : ℝ≥0, 0 < δ → (B - δ) * G ≤ T * (S + δ * N)) :
    B * G ≤ T * S := by
  have hM := ENNReal.add_ne_top.mpr ⟨hG, ENNReal.mul_ne_top hT hN⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hM (ENNReal.coe_ne_zero.2 hε.ne')
  calc
    B * G ≤ ((B - δ) + δ) * G := mul_le_mul' le_tsub_add le_rfl
    _ = (B - δ) * G + δ * G := add_mul _ _ _
    _ ≤ T * (S + δ * N) + δ * G := add_le_add (h δ hδ) le_rfl
    _ = T * S + δ * (G + T * N) := by simp only [mul_add]; ac_rfl
    _ ≤ _ := add_le_add le_rfl hδε.le

end ENNReal
