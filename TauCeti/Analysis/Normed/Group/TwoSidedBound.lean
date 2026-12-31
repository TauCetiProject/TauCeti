/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Two-sided norm bounds over finite unions

Let `φ y : G → V y` be maps between seminormed groups, indexed by parameters `y`. If
`a ‖v‖ ≤ ‖φ y v‖ ≤ b ‖v‖` for all `v` and all `y` in each of finitely many sets of parameters, with
constants `a > 0` and `b` depending on the set, then the same holds over their union with one pair
of constants (`TauCeti.exists_pos_forall_mul_norm_le_norm_le_mul_norm_iUnion`). This is how bounds
for a family of linear maps proved separately over a compact set and over finitely many ends of a
domain combine into bounds over the whole domain.
-/

public section

open Set

namespace TauCeti

/-- **Two-sided norm bounds over a finite union.** If maps `φ y` between normed spaces satisfy
`a ‖v‖ ≤ ‖φ y v‖ ≤ b ‖v‖` over each of finitely many sets of parameters `y`, with constants `a > 0`
and `b` depending on the set, then they do over the union, with one pair of constants. -/
theorem exists_pos_forall_mul_norm_le_norm_le_mul_norm_iUnion {κ Y G : Type*} [Finite κ]
    [SeminormedAddCommGroup G] {V : Y → Type*} [∀ y, SeminormedAddCommGroup (V y)]
    {φ : ∀ y, G → V y} {S : κ → Set Y}
    (h : ∀ k, ∃ a > 0, ∃ b, ∀ y ∈ S k, ∀ v, a * ‖v‖ ≤ ‖φ y v‖ ∧ ‖φ y v‖ ≤ b * ‖v‖) :
    ∃ a > 0, ∃ b, ∀ y ∈ ⋃ k, S k, ∀ v, a * ‖v‖ ≤ ‖φ y v‖ ∧ ‖φ y v‖ ≤ b * ‖v‖ := by
  choose a ha b hab using h
  obtain ⟨A, hA⟩ := (finite_range fun k ↦ (a k)⁻¹).bddAbove
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  refine ⟨(max A 1)⁻¹, by positivity, B, fun y hy v ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  have hAk : (max A 1)⁻¹ ≤ a k :=
    inv_le_of_inv_le₀ (ha k) ((hA (mem_range_self k)).trans (le_max_left _ _))
  exact ⟨(mul_le_mul_of_nonneg_right hAk (norm_nonneg v)).trans (hab k y hk v).1,
    (hab k y hk v).2.trans (mul_le_mul_of_nonneg_right (hB (mem_range_self k)) (norm_nonneg v))⟩

end TauCeti
