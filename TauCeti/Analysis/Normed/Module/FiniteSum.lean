/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Group.FiniteSum

/-!
# Lower bounds for norms of finite sums in normed spaces

If `n` vectors are within `C` of a vector `x`, then their sum is within `n C` of `n x`, so its norm
is at least `n (‖x‖ - C)` (`TauCeti.card_mul_norm_sub_le_norm_sum`).
-/

public section

namespace TauCeti

/-- If `‖v i - x‖ ≤ C` for every `i ∈ s`, then `#s (‖x‖ - C) ≤ ‖∑ i ∈ s, v i‖`. -/
theorem card_mul_norm_sub_le_norm_sum {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {v : ι → E} {x : E} {C : ℝ} (h : ∀ i ∈ s, ‖v i - x‖ ≤ C) :
    s.card * (‖x‖ - C) ≤ ‖∑ i ∈ s, v i‖ := by
  have hsum := norm_sum_le_norm_sum_add_card_mul (Q := AddMonoidHom.id E) (fun _ ↦ le_rfl)
    (f := fun _ ↦ x) fun i hi ↦ (norm_sub_rev _ _).trans_le (h i hi)
  simp only [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hsum
  linarith

end TauCeti
