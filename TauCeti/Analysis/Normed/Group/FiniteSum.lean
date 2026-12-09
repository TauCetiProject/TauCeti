/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Norms of finite sums compared through a contraction

Let `Q` be an additive map between seminormed groups that does not increase norms,
`‖Q y‖ ≤ ‖y‖`. If each term `f i` of a finite sum is within `C` of `Q (g i)`, then the sum of the
`f i` is at most the sum of the `g i` plus `n C`, where `n` is the number of terms
(`TauCeti.norm_sum_le_norm_sum_add_card_mul`). Typical contractions are orthogonal projections
and their complements, which compare a sum with its component in a subspace.

A sum `∑ i ∈ s, w i * ‖y i‖` with nonnegative real weights `w` is nonnegative
(`TauCeti.sum_mul_norm_nonneg`).
-/

public section

namespace TauCeti

/-- If `Q` is an additive map with `‖Q y‖ ≤ ‖y‖` and `‖f i - Q (g i)‖ ≤ C` for every `i ∈ s`, then
`‖∑ i ∈ s, f i‖ ≤ ‖∑ i ∈ s, g i‖ + #s C`. -/
theorem norm_sum_le_norm_sum_add_card_mul {ι E F 𝓕 : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [FunLike 𝓕 E F] [AddMonoidHomClass 𝓕 E F] {Q : 𝓕}
    (hQ : ∀ y, ‖Q y‖ ≤ ‖y‖) {s : Finset ι} {f : ι → F} {g : ι → E} {C : ℝ}
    (h : ∀ i ∈ s, ‖f i - Q (g i)‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ ‖∑ i ∈ s, g i‖ + s.card * C := by
  calc ‖∑ i ∈ s, f i‖ = ‖Q (∑ i ∈ s, g i) + ∑ i ∈ s, (f i - Q (g i))‖ := by
        rw [map_sum, ← Finset.sum_add_distrib]
        simp only [add_sub_cancel]
    _ ≤ ‖∑ i ∈ s, g i‖ + s.card * C :=
      (norm_add_le _ _).trans (add_le_add (hQ _) (norm_sum_le_of_le s h |>.trans_eq (by simp)))

/-- A finite sum of norms with nonnegative real weights is nonnegative:
`0 ≤ ∑ i ∈ s, w i * ‖y i‖` if `0 ≤ w i` for every `i ∈ s`. -/
theorem sum_mul_norm_nonneg {ι E : Type*} [SeminormedAddGroup E] {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (y : ι → E) : 0 ≤ ∑ i ∈ s, w i * ‖y i‖ :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (norm_nonneg _)

end TauCeti
