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

Perturbing the terms of a finite family by `bᵢ` changes its sum of squared norms by a controlled
amount: `∑ᵢ ‖aᵢ + bᵢ‖² ≤ 2 ∑ᵢ ‖aᵢ‖² + 2 (∑ᵢ ‖bᵢ‖)²` (`TauCeti.sum_norm_add_sq_le`).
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

/-- Perturbing the terms of a finite family by `b i` changes its sum of squared norms by a
controlled amount: `∑ᵢ ‖aᵢ + bᵢ‖² ≤ 2 ∑ᵢ ‖aᵢ‖² + 2 (∑ᵢ ‖bᵢ‖)²`. -/
theorem sum_norm_add_sq_le {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (a b : ι → E) :
    ∑ i ∈ s, ‖a i + b i‖ ^ 2 ≤ 2 * ∑ i ∈ s, ‖a i‖ ^ 2 + 2 * (∑ i ∈ s, ‖b i‖) ^ 2 := by
  calc ∑ i ∈ s, ‖a i + b i‖ ^ 2 ≤ ∑ i ∈ s, (2 * ‖a i‖ ^ 2 + 2 * ‖b i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by
          nlinarith [norm_add_le (a i) (b i), norm_nonneg (a i + b i), sq_nonneg (‖a i‖ - ‖b i‖)]
    _ = 2 * ∑ i ∈ s, ‖a i‖ ^ 2 + 2 * ∑ i ∈ s, ‖b i‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (b i)

end TauCeti
