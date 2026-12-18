/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Sup-norm and sums of squared coordinate norms

This file compares the sup norm of a function on a finite type with the sum of the squares of its
coordinate norms.
-/

namespace Pi

public section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The square of the sup norm is at most the sum of the squared coordinate norms. -/
theorem norm_sq_le_sum_norm_sq (v : ι → E) : ‖v‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      let _ := hι
      have hv : v = 0 := Subsingleton.elim _ _
      simp [hv]
  | inr hι =>
      let _ := hι
      obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm v
      rw [← hi]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)

/-- The sum of squared coordinate norms is at most the cardinality times the squared sup norm. -/
theorem sum_norm_sq_le_card_mul_norm_sq (v : ι → E) :
    ∑ i, ‖v i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  calc
    ∑ i, ‖v i‖ ^ 2 ≤ ∑ _ : ι, ‖v‖ ^ 2 := by
      gcongr with i
      exact norm_le_pi_norm v i
    _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp

end

end Pi
