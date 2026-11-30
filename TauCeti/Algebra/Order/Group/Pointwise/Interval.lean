/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Pointwise operations on intervals and order-connected sets

The `k`-fold sumset of an interval `[a, b]` is contained in `[k • a, k • b]`
(`Set.nsmul_Icc_subset`), and inversion and negation preserve order-connectedness in ordered groups
(`Set.OrdConnected.inv`, `Set.OrdConnected.neg`).
-/

public section

open scoped Pointwise

namespace Set

/-- The `k`-fold sumset of a closed interval lies between the corresponding multiples of its
endpoints. -/
theorem nsmul_Icc_subset {A : Type*} [AddMonoid A] [Preorder A] [AddLeftMono A]
    [AddRightMono A] (a b : A) (k : ℕ) : k • Icc a b ⊆ Icc (k • a) (k • b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [succ_nsmul]
    exact (add_subset_add ih Subset.rfl).trans (Icc_add_Icc_subset _ _ _ _)

/-- Inversion preserves order-connectedness in an ordered group. -/
@[to_additive /-- Negation preserves order-connectedness in an ordered additive group. -/]
theorem OrdConnected.inv {α : Type*} [Group α] [Preorder α] [MulLeftMono α] [MulRightMono α]
    {I : Set α} (hI : I.OrdConnected) : I⁻¹.OrdConnected := by
  rw [← Set.inv_preimage]
  exact hI.preimage_anti fun _ _ h ↦ inv_le_inv_iff.2 h

end Set
