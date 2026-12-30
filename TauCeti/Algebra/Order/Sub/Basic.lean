/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Truncated subtraction, infima, and clamping

In a semilattice with ordered subtraction, the positive part `x ↦ (x - t) ⊔ 0` is monotone
(`TauCeti.monotone_sup_sub_zero`). In a linearly ordered commutative additive monoid with ordered
subtraction and `ExistsAddOfLE` (including ordered abelian groups as well as `ℕ`, `ℝ≥0`, and
`ℝ≥0∞`), adding the positive part of `b - a` to `a` gives `max a b`
(`TauCeti.add_max_sub_zero_eq_max`), and clamping `t` to `[0, a + b]` for `0 ≤ a` and `0 ≤ b` is
the sum of clamping `t` to `[0, a]` and clamping `t - a` to `[0, b]` (`TauCeti.max_zero_min_add`).

In a canonically ordered additive commutative monoid, subtracting an element disjoint
from the minuend leaves the minuend unchanged.

In a linearly ordered one where addition is order-cancellable (such as `ℕ` or `ℝ≥0`), the
interval `[t - s₂, t - s₁]` has the same length as `[min s₁ t, min s₂ t]`
(`TauCeti.tsub_tsub_tsub_eq_min_tsub_min`): reflecting times in `t` preserves the lengths of
intervals, once both are truncated to `[0, t]`. For `a ≤ b`, an infimum over `[a, b]` is an infimum
over `[0, b - a]` after translation by `a` (`TauCeti.iInf_Icc_eq_iInf_Iic_add`).
-/

public section

namespace TauCeti

/-- The positive part `x ↦ (x - t) ⊔ 0` of `x - t` is monotone in `x`. -/
theorem monotone_sup_sub_zero {α : Type*} [Add α] [Zero α] [Sub α] [SemilatticeSup α]
    [OrderedSub α] (t : α) : Monotone fun x : α ↦ (x - t) ⊔ 0 :=
  fun _ _ hxy ↦ sup_le_sup (tsub_le_iff_right.2 (hxy.trans le_tsub_add)) le_rfl

section ExistsAddOfLE

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [Sub α] [OrderedSub α] [ExistsAddOfLE α]

/-- An element plus the positive part of the excess of another over it is their maximum. -/
theorem add_max_sub_zero_eq_max (a b : α) : a + max (b - a) 0 = max a b := by
  have : AddLeftMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_left.1 (add_tsub_le_left.trans h)⟩
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    rcases le_total 0 (b - a) with h0 | h0
    · rw [max_eq_left h0, add_tsub_cancel_of_le h]
    · rw [max_eq_right h0, add_zero, le_antisymm h (tsub_nonpos.1 h0)]
  · rw [max_eq_left h, max_eq_right (tsub_nonpos.2 h), add_zero]

/-- Clamping `t` to `[0, a + b]` is the sum of clamping `t` to `[0, a]` and clamping the remaining
time `t - a` to `[0, b]`. -/
theorem max_zero_min_add {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : α) :
    max 0 (min t (a + b)) = max 0 (min t a) + max 0 (min (t - a) b) := by
  have : AddLeftMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_left.1 (add_tsub_le_left.trans h)⟩
  rcases le_total t a with hta | hat
  · have htab : t ≤ a + b := hta.trans (le_add_of_nonneg_right hb)
    rw [min_eq_left htab, min_eq_left hta,
      max_eq_left ((min_le_left _ _).trans (tsub_nonpos.2 hta)), add_zero]
  · rw [min_eq_right hat, max_eq_right ha]
    rcases le_total t (a + b) with htab | hab
    · have htb : t - a ≤ b := tsub_le_iff_left.2 htab
      rw [min_eq_left htab, max_eq_right (ha.trans hat), min_eq_left htb, max_comm,
        add_max_sub_zero_eq_max, max_eq_right hat]
    · rw [min_eq_right hab, max_eq_right (add_nonneg ha hb)]
      rcases le_total b (t - a) with hbt | htb
      · rw [min_eq_right hbt, max_eq_right hb]
      · rw [min_eq_left htb, max_comm, add_max_sub_zero_eq_max, max_eq_right hat]
        exact le_antisymm hab (tsub_le_iff_left.1 htb)

end ExistsAddOfLE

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

end TauCeti
