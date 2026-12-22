/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Sub.Basic

/-!
# Truncated subtraction and infima

In a canonically ordered additive commutative monoid, subtracting an element disjoint
from the minuend leaves the minuend unchanged.

In a linearly ordered one where addition is order-cancellable (such as `ℕ` or `ℝ≥0`), the
interval `[t - s₂, t - s₁]` has the same length as `[min s₁ t, min s₂ t]`
(`TauCeti.tsub_tsub_tsub_eq_min_tsub_min`): reflecting times in `t` preserves the lengths of
intervals, once both are truncated to `[0, t]`.
-/

public section

namespace TauCeti

/-- If the infimum of two elements is zero, subtracting the second leaves the first unchanged. -/
theorem tsub_eq_left_of_inf_eq_zero {M : Type*} [AddCommMonoid M] [SemilatticeInf M]
    [CanonicallyOrderedAdd M] [Sub M] [OrderedSub M] {a b : M} (h : a ⊓ b = 0) : a - b = a := by
  refine le_antisymm tsub_le_self ?_
  have hle : a - (a - b) ≤ a ⊓ b := le_inf tsub_le_self tsub_tsub_le
  simpa only [h, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] using hle

/-- In a linearly ordered canonically ordered monoid where addition is order-cancellable (such as
`ℕ` or `ℝ≥0`, but not `ℕ∞`), the lengths of `[t - s₂, t - s₁]` and of `[min s₁ t, min s₂ t]`
agree under truncated subtraction. Both are `0` when `s₂ ≤ s₁`. -/
theorem tsub_tsub_tsub_eq_min_tsub_min {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] [Sub M] [OrderedSub M] [AddLeftReflectLE M] {t s₁ s₂ : M} :
    (t - s₁) - (t - s₂) = min s₂ t - min s₁ t := by
  rcases le_total s₁ s₂ with h | h
  swap
  · rw [tsub_eq_zero_of_le (tsub_le_tsub_left h t), tsub_eq_zero_of_le (min_le_min_right t h)]
  rcases le_total s₂ t with h₂ | h₂
  · rw [min_eq_left h₂, min_eq_left (h.trans h₂), tsub_tsub_tsub_cancel_left h₂]
  · rw [tsub_eq_zero_of_le h₂, tsub_zero, min_eq_right h₂]
    rcases le_total s₁ t with h₁ | h₁
    · rw [min_eq_left h₁]
    · rw [tsub_eq_zero_of_le h₁, min_eq_right h₁, tsub_self]

end TauCeti
