/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cover
public import Mathlib.Order.Sum.Order

/-!
# Covers, minimal and maximal elements in disjoint and ordinal sums

In the disjoint sum `α ⊕ β` of two orders, elements of different summands are incomparable, so
covers and minimal and maximal elements are those of the summands. In the ordinal sum `α ⊕ₗ β`
every element of `α` lies below every element of `β`. There the covers inside a summand are again
those of the summand, and `b : β` covers `a : α` exactly when `a` is maximal in `α` and `b` is
minimal in `β` (`Sum.Lex.inl_covBy_inr_iff`). If both summands are nonempty, the minimal elements
of the ordinal sum are those of `α` and its maximal elements are those of `β`.

The statement and proof of `Sum.Lex.inl_covBy_inr_iff` are modelled on Mathlib's
`Prod.Lex.toLex_covBy_toLex_iff` for lexicographic products.
-/

public section

namespace Sum

variable {α β : Type*}

section LT

variable [LT α] [LT β]

/-- The covers between elements of the first summand of a disjoint sum are its covers. -/
@[simp]
theorem inl_covBy_inl_iff {a a' : α} : (inl a : α ⊕ β) ⋖ inl a' ↔ a ⋖ a' := by
  simp [CovBy]

/-- The covers between elements of the second summand of a disjoint sum are its covers. -/
@[simp]
theorem inr_covBy_inr_iff {b b' : β} : (inr b : α ⊕ β) ⋖ inr b' ↔ b ⋖ b' := by
  simp [CovBy]

/-- In a disjoint sum, no element of the second summand covers one of the first. -/
@[simp]
theorem not_inl_covBy_inr {a : α} {b : β} : ¬(inl a : α ⊕ β) ⋖ inr b :=
  fun h => not_inl_lt_inr h.lt

/-- In a disjoint sum, no element of the first summand covers one of the second. -/
@[simp]
theorem not_inr_covBy_inl {a : α} {b : β} : ¬(inr b : α ⊕ β) ⋖ inl a :=
  fun h => not_inr_lt_inl h.lt

end LT

section LE

variable [LE α] [LE β]

/-- An element of the first summand is minimal in a disjoint sum exactly when it is minimal in
that summand. -/
@[simp]
theorem isMin_inl_iff {a : α} : IsMin (inl a : α ⊕ β) ↔ IsMin a := by
  simp [IsMin]

/-- An element of the second summand is minimal in a disjoint sum exactly when it is minimal in
that summand. -/
@[simp]
theorem isMin_inr_iff {b : β} : IsMin (inr b : α ⊕ β) ↔ IsMin b := by
  simp [IsMin]

/-- An element of the first summand is maximal in a disjoint sum exactly when it is maximal in
that summand. -/
@[simp]
theorem isMax_inl_iff {a : α} : IsMax (inl a : α ⊕ β) ↔ IsMax a := by
  simp [IsMax]

/-- An element of the second summand is maximal in a disjoint sum exactly when it is maximal in
that summand. -/
@[simp]
theorem isMax_inr_iff {b : β} : IsMax (inr b : α ⊕ β) ↔ IsMax b := by
  simp [IsMax]

end LE

namespace Lex

section LT

variable [LT α] [LT β]

/-- The covers between elements of the first summand of an ordinal sum are its covers. -/
@[simp]
theorem inl_covBy_inl_iff {a a' : α} : (toLex (inl a) : α ⊕ₗ β) ⋖ toLex (inl a') ↔ a ⋖ a' := by
  simp [CovBy]

/-- The covers between elements of the second summand of an ordinal sum are its covers. -/
@[simp]
theorem inr_covBy_inr_iff {b b' : β} : (toLex (inr b) : α ⊕ₗ β) ⋖ toLex (inr b') ↔ b ⋖ b' := by
  simp [CovBy]

/-- In an ordinal sum, no element of the first summand covers one of the second. -/
@[simp]
theorem not_inr_covBy_inl {a : α} {b : β} : ¬(toLex (inr b) : α ⊕ₗ β) ⋖ toLex (inl a) :=
  fun h => not_inr_lt_inl h.lt

end LT

/-- In an ordinal sum, an element `b` of the second summand covers an element `a` of the first
exactly when `a` is maximal in the first summand and `b` is minimal in the second. -/
@[simp]
theorem inl_covBy_inr_iff [Preorder α] [Preorder β] {a : α} {b : β} :
    (toLex (inl a) : α ⊕ₗ β) ⋖ toLex (inr b) ↔ IsMax a ∧ IsMin b := by
  simp [CovBy, isMax_iff_forall_not_lt, isMin_iff_forall_not_lt]

section LE

variable [LE α] [LE β]

/-- An element of the first summand is minimal in an ordinal sum exactly when it is minimal in
that summand. -/
@[simp]
theorem isMin_inl_iff {a : α} : IsMin (toLex (inl a) : α ⊕ₗ β) ↔ IsMin a := by
  simp [IsMin]

/-- An element of the second summand is maximal in an ordinal sum exactly when it is maximal in
that summand. -/
@[simp]
theorem isMax_inr_iff {b : β} : IsMax (toLex (inr b) : α ⊕ₗ β) ↔ IsMax b := by
  simp [IsMax]

/-- An element of the second summand is minimal in an ordinal sum exactly when the first summand is
empty and the element is minimal in the second. -/
@[simp]
theorem isMin_inr_iff {b : β} : IsMin (toLex (inr b) : α ⊕ₗ β) ↔ IsEmpty α ∧ IsMin b := by
  simp [IsMin, isEmpty_iff]

/-- An element of the first summand is maximal in an ordinal sum exactly when the second summand is
empty and the element is maximal in the first. -/
@[simp]
theorem isMax_inl_iff {a : α} : IsMax (toLex (inl a) : α ⊕ₗ β) ↔ IsEmpty β ∧ IsMax a := by
  simp [IsMax, isEmpty_iff, and_comm]

end LE

end Lex

end Sum
