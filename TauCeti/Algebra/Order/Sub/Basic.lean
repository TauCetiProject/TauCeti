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
(`TauCeti.monotone_sup_sub_zero`). In a lattice-ordered commutative additive monoid with ordered
subtraction and `ExistsAddOfLE` (including lattice-ordered abelian groups as well as `ℕ`, `ℝ≥0`,
`ℝ≥0∞` and their products), every `a` satisfies `a - a = 0`
(`TauCeti.sub_self_eq_zero_of_existsAddOfLE`), adding the positive part of `b - a` to `a` gives
`a ⊔ b` (`TauCeti.add_sup_sub_zero_eq_sup`) and adding it to `a ⊓ b` gives `b`
(`TauCeti.inf_add_sup_sub_zero_eq_right`). Clamping `t` to `[0, a + b]` for `0 ≤ a` and `0 ≤ b` is
the sum of clamping `t` to `[0, a]` and clamping `t - a` to `[0, b]` (`TauCeti.sup_zero_inf_add`).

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

/-- The positive part `x ↦ (x - t) ⊔ 0` of `x - t` is monotone in `x`. -/
theorem monotone_sup_sub_zero {α : Type*} [Add α] [Zero α] [Sub α] [SemilatticeSup α]
    [OrderedSub α] (t : α) : Monotone fun x : α ↦ (x - t) ⊔ 0 :=
  fun _ _ hxy ↦ sup_le_sup (tsub_le_iff_right.2 (hxy.trans le_tsub_add)) le_rfl

section ExistsAddOfLE

/-- With ordered subtraction and `ExistsAddOfLE`, subtracting an element from itself gives `0`.
Neither cancellation, commutativity nor a canonical order is needed. -/
theorem sub_self_eq_zero_of_existsAddOfLE {α : Type*} [AddMonoid α] [PartialOrder α] [Sub α]
    [OrderedSub α] [ExistsAddOfLE α] (a : α) : a - a = 0 := by
  have : AddRightMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_right.1 (add_tsub_le_right.trans h)⟩
  have h0 : a - a ≤ 0 := tsub_le_iff_right.2 (zero_add a).ge
  have ha : a - a + a = a := le_antisymm (by simpa using add_le_add_left h0 a) le_tsub_add
  have h2 : a - a ≤ a - a + (a - a) := tsub_le_iff_right.2 (by rw [add_assoc, ha, ha])
  obtain ⟨u, hu⟩ := exists_add_of_le h0
  refine h0.antisymm ?_
  calc 0 = a - a + u := hu
    _ ≤ a - a + (a - a) + u := add_le_add_left h2 u
    _ = a - a := by rw [add_assoc, ← hu, add_zero]

/-- An element plus the positive part of the excess of another over it is their supremum. -/
theorem add_sup_sub_zero_eq_sup {α : Type*} [AddCommMonoid α] [SemilatticeSup α] [Sub α]
    [OrderedSub α] [ExistsAddOfLE α] (a b : α) : a + ((b - a) ⊔ 0) = a ⊔ b := by
  have : AddLeftMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_left.1 (add_tsub_le_left.trans h)⟩
  refine le_antisymm ?_ (sup_le (le_add_of_nonneg_right le_sup_right)
    (tsub_le_iff_left.1 le_sup_left))
  calc a + ((b - a) ⊔ 0) ≤ a + (a ⊔ b - a) := add_le_add_right
        (sup_le (tsub_le_tsub_right le_sup_right a)
          ((sub_self_eq_zero_of_existsAddOfLE a).ge.trans (tsub_le_tsub_right le_sup_left a))) a
    _ = a ⊔ b := add_tsub_cancel_of_le le_sup_left

section Lattice

variable {α : Type*} [AddCommMonoid α] [Lattice α] [Sub α] [OrderedSub α] [ExistsAddOfLE α]

/-- The infimum of two elements plus the positive part of the excess of the second over the first
is the second. -/
theorem inf_add_sup_sub_zero_eq_right (a b : α) : a ⊓ b + ((b - a) ⊔ 0) = b := by
  have : AddLeftMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_left.1 (add_tsub_le_left.trans h)⟩
  have h : a ⊓ b + ((b - a ⊓ b) ⊔ 0) = b := by
    rw [add_sup_sub_zero_eq_sup, sup_eq_right.2 inf_le_right]
  refine le_antisymm ((add_le_add_right (sup_le_sup_right (tsub_le_tsub_left inf_le_left b) 0)
    _).trans h.le) ?_
  -- `b` is below both `a + (b - a) ⊔ 0` and `b + (b - a) ⊔ 0`, hence below their infimum.
  rw [← tsub_le_iff_right]
  exact le_inf (tsub_le_iff_right.2 (tsub_le_iff_left.1 le_sup_left))
    (tsub_le_iff_right.2 (le_add_of_nonneg_right le_sup_right))

/-- Clamping `t` to `[0, a]` can be done in either order, even if the lattice is not modular. -/
private theorem sup_inf_eq_of_nonneg {a : α} (ha : 0 ≤ a) (t : α) : 0 ⊔ (t ⊓ a) = (0 ⊔ t) ⊓ a := by
  have : AddLeftMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_left.1 (add_tsub_le_left.trans h)⟩
  refine le_antisymm (sup_le (le_inf le_sup_left ha) (inf_le_inf_right _ le_sup_right)) ?_
  -- Every `y` is `0 ⊓ y + 0 ⊔ y`; compare after adding the invertible element `0 ⊓ t`.
  have hsum (y : α) : 0 ⊓ y + (0 ⊔ y) = y := by
    simpa only [tsub_zero, sup_comm] using inf_add_sup_sub_zero_eq_right 0 y
  obtain ⟨u, hu⟩ := exists_add_of_le (inf_le_left : 0 ⊓ t ≤ 0)
  have h : 0 ⊓ t + (0 ⊔ t) ⊓ a ≤ 0 ⊓ t + (0 ⊔ (t ⊓ a)) := by
    have hw : 0 ⊓ (t ⊓ a) = 0 ⊓ t := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans ha)]
    rw [← hw, hsum, hw]
    exact le_inf ((add_le_add_right inf_le_left _).trans (hsum t).le)
      ((add_le_add inf_le_left inf_le_right).trans (zero_add a).le)
  simpa only [← add_assoc, add_comm u (0 ⊓ t), ← hu, zero_add] using add_le_add_right h u

/-- Clamping `t` to `[0, a + b]` is the sum of clamping `t` to `[0, a]` and clamping the remaining
time `t - a` to `[0, b]`. -/
theorem sup_zero_inf_add {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : α) :
    0 ⊔ (t ⊓ (a + b)) = (0 ⊔ (t ⊓ a)) + (0 ⊔ ((t - a) ⊓ b)) := by
  have : AddLeftMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_left.1 (add_tsub_le_left.trans h)⟩
  rw [sup_inf_eq_of_nonneg (add_nonneg ha hb), sup_inf_eq_of_nonneg ha, sup_inf_eq_of_nonneg hb]
  have hr : (0 ⊔ t) ⊓ a + (0 ⊔ (t - a)) = 0 ⊔ t := by
    have h : (0 ⊔ t - a) ⊔ 0 = 0 ⊔ (t - a) := by
      refine le_antisymm (sup_le (tsub_le_iff_right.2 (sup_le (add_nonneg le_sup_left ha)
        (tsub_le_iff_right.1 le_sup_right))) le_sup_left)
        (sup_le le_sup_right ((tsub_le_tsub_right le_sup_right a).trans le_sup_left))
    simpa only [h, inf_comm] using inf_add_sup_sub_zero_eq_right a (0 ⊔ t)
  refine le_antisymm ?_ (le_inf ((add_le_add_right inf_le_left _).trans hr.le)
    (add_le_add inf_le_right inf_le_right))
  rw [← tsub_le_iff_left]
  refine le_inf (tsub_le_iff_left.2 (inf_le_left.trans hr.ge)) (tsub_le_iff_left.2 ?_)
  rw [← tsub_le_iff_right]
  exact le_inf (tsub_le_iff_right.2 (inf_le_left.trans (le_add_of_nonneg_right hb)))
    (tsub_le_iff_right.2 inf_le_right)

end Lattice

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
