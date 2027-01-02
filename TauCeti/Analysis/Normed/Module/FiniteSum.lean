/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Normed.Group.FiniteSum

/-!
# Bounds for norms of finite sums in normed spaces

If `n` vectors are within `C` of a vector `x`, then their sum is within `n C` of `n x`, so its norm
is at least `n (‖x‖ - C)` (`TauCeti.card_mul_norm_sub_le_norm_sum`).

By the Cauchy–Schwarz inequality, the squared norm of a linear combination is at most the sum of the
squared norms of its coefficients times the sum of the squared norms of its vectors
(`TauCeti.norm_sum_smul_sq_le`).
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

/-- **Cauchy–Schwarz for linear combinations.** The squared norm of `∑ i ∈ s, c i • v i` is at most
`∑ i ∈ s, ‖c i‖ ^ 2` times `∑ i ∈ s, ‖v i‖ ^ 2`. -/
theorem norm_sum_smul_sq_le {ι A E : Type*} [SeminormedAddGroup A] [SeminormedAddCommGroup E]
    [SMulZeroClass A E] [IsBoundedSMul A E] (s : Finset ι) (c : ι → A) (v : ι → E) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * ∑ i ∈ s, ‖v i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le_of_le s fun i _ ↦ norm_smul_le (c i) (v i)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s _ _)

end TauCeti
