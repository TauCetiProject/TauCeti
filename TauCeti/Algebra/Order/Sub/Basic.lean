/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Truncated subtraction and infima

In a canonically ordered additive commutative monoid, subtracting an element disjoint
from the minuend leaves the minuend unchanged.

In a linearly ordered one where addition is order-cancellable (such as `ℕ` or `ℝ≥0`), the
interval `[t - s₂, t - s₁]` has the same length as `[min s₁ t, min s₂ t]`
(`TauCeti.tsub_tsub_tsub_eq_min_tsub_min`): reflecting times in `t` preserves the lengths of
intervals, once both are truncated to `[0, t]`. For `a ≤ b`, an infimum over `[a, b]` is an infimum
over `[0, b - a]` after translation by `a` (`TauCeti.iInf_Icc_eq_iInf_Iic_add`), and when addition
is order-cancellable (`AddLeftReflectLE`), reflecting `[0, m - n]` onto `[n, m]` by `k ↦ m - k`
preserves suprema and infima (`TauCeti.biSup_Iic_tsub_eq_biSup_Icc`,
`TauCeti.biInf_Iic_tsub_eq_biInf_Icc`).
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

/-- For `a ≤ b`, the infimum of `f` over `[a, b]` is the infimum over `[0, b - a]` of the translate
`v ↦ f (a + v)`. -/
theorem iInf_Icc_eq_iInf_Iic_add {M β : Type*} [AddCommMonoid M] [PartialOrder M]
    [CanonicallyOrderedAdd M] [Sub M] [OrderedSub M] [InfSet β]
    (f : M → β) {a b : M} (hab : a ≤ b) :
    ⨅ u : Set.Icc a b, f u = ⨅ v : Set.Iic (b - a), f (a + v) := by
  have h : (a + ·) '' Set.Iic (b - a) = Set.Icc a b := by
    refine Set.Subset.antisymm ?_ fun u hu ↦
      ⟨u - a, tsub_le_tsub_right hu.2 a, add_tsub_cancel_of_le hu.1⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨le_self_add, add_le_of_le_tsub_left_of_le hab (Set.mem_Iic.1 hv)⟩
  rw [← sInf_image', ← sInf_image' (f := fun v ↦ f (a + v)), ← h, Set.image_image]

/-- **Reversing the indices up to `m`.** For `n ≤ m`, the supremum over `k ≤ m - n` of
`k ↦ f (m - k)` is the supremum of `f` over `[n, m]`. -/
@[to_dual (dont_translate := M) biInf_Iic_tsub_eq_biInf_Icc /-- **Reversing the indices up to
`m`.** For `n ≤ m`, the infimum over `k ≤ m - n` of `k ↦ f (m - k)` is the infimum of `f` over
`[n, m]`. -/]
theorem biSup_Iic_tsub_eq_biSup_Icc {M α : Type*} [AddCommMonoid M] [PartialOrder M]
    [CanonicallyOrderedAdd M] [Sub M] [OrderedSub M] [AddLeftReflectLE M] [CompleteLattice α]
    (f : M → α) {n m : M} (hnm : n ≤ m) :
    ⨆ k ∈ Set.Iic (m - n), f (m - k) = ⨆ i ∈ Set.Icc n m, f i :=
  le_antisymm
    (iSup₂_le fun k hk ↦
      le_biSup f ⟨le_tsub_of_add_le_right (add_le_of_le_tsub_left_of_le hnm hk), tsub_le_self⟩)
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le (m - i) (tsub_le_tsub_left hi.1 m)
      (by rw [tsub_tsub_cancel_of_le hi.2]))

end TauCeti
