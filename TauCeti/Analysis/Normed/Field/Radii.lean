/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Fitting a field norm between two balls

The norm of an element of a nontrivially normed field need not separate two radii.
Nevertheless, between two concentric open balls of distinct positive radii there is
a closed ball of radius in the value group. This allows a single argument for discrete
and dense value groups when bounding lattice gauges.
-/

public section

open Set

/-- Given positive radii `t < R`, some nonzero scalar has norm below `R` dominating
all norms strictly below `t`. -/
theorem NormedField.exists_norm_lt_forall_norm_le (K : Type*) [NontriviallyNormedField K]
    {t R : ℝ} (ht₀ : 0 < t) (ht : t < R) :
    ∃ a : K, a ≠ 0 ∧ ‖a‖ < R ∧ ∀ b : K, ‖b‖ < t → ‖b‖ ≤ ‖a‖ := by
  have hR : 0 < R := ht₀.trans ht
  -- Pick a norm below R dominating every norm below t. Multiplication by any
  -- ratio b/a with ‖b‖ < t preserves the cut below R if ‖a‖ is close to its supremum.
  let S := norm '' {c : K | ‖c‖ < R}
  have hbd : BddAbove S := ⟨R, by rintro _ ⟨c, hc, rfl⟩; exact le_of_lt hc⟩
  obtain ⟨u, hu, huR⟩ := NormedField.exists_norm_lt K hR
  have huS : ‖u‖ ∈ S := ⟨u, huR, rfl⟩
  have hS := hu.trans_le (le_csSup hbd huS)
  have hlt : sSup S * t / R < sSup S :=
    (div_lt_iff₀ hR).mpr (mul_lt_mul_of_pos_left ht hS)
  obtain ⟨_, ⟨a, haR, rfl⟩, hat⟩ := exists_lt_of_lt_csSup ⟨_, huS⟩ hlt
  have ha₀ : 0 < ‖a‖ := (div_pos (mul_pos hS ht₀) hR).trans hat
  refine ⟨a, norm_pos_iff.mp ha₀, haR, fun b hbt ↦ le_of_not_gt fun hab ↦ ?_⟩
  apply (div_lt_self hS ((one_lt_div ha₀).mpr hab)).not_ge
  refine csSup_le ⟨_, huS⟩ ?_
  rintro _ ⟨c, hcR, rfl⟩
  rw [le_div_iff₀ (div_pos (ha₀.trans hab) ha₀), ← norm_div, ← norm_mul]
  apply le_csSup hbd
  refine ⟨_, ?_, rfl⟩
  rw [mem_ofPred_eq, norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ ha₀, mul_comm R]
  exact (mul_le_mul (le_csSup hbd ⟨c, hcR, rfl⟩) hbt.le (norm_nonneg _) hS.le).trans_lt
    ((div_lt_iff₀ hR).mp hat)
