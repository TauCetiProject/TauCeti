/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cover
public import Mathlib.Order.Sum.Order

/-!
# Covers and extremal elements of disjoint and ordinal sums

This file describes the covering relation `⋖`, the minimal elements and the maximal elements of the
disjoint sum `α ⊕ β` and of the ordinal sum `α ⊕ₗ β` of two orders.

In the disjoint sum everything happens inside the summands. In the ordinal sum, where every element
of `α` lies below every element of `β`, the covers inside the summands are the covers of `α` and of
`β`, and `b : β` covers `a : α` exactly when `a` is maximal in `α` and `b` is minimal in `β`
(`Sum.Lex.inl_covBy_inr_iff`).
-/

public section

namespace Sum

variable {α β : Type*}

section Disjoint

section LT

variable [LT α] [LT β]

/-- The covers inside the left summand of a disjoint sum are the covers of that summand. -/
@[simp]
theorem inl_covBy_inl_iff {a b : α} : (inl a : α ⊕ β) ⋖ inl b ↔ a ⋖ b := by
  simp [CovBy]

/-- The covers inside the right summand of a disjoint sum are the covers of that summand. -/
@[simp]
theorem inr_covBy_inr_iff {a b : β} : (inr a : α ⊕ β) ⋖ inr b ↔ a ⋖ b := by
  simp [CovBy]

/-- In a disjoint sum no element of the right summand covers one of the left summand. -/
@[simp]
theorem not_inl_covBy_inr {a : α} {b : β} : ¬inl a ⋖ inr b :=
  fun h ↦ not_inl_lt_inr h.lt

/-- In a disjoint sum no element of the left summand covers one of the right summand. -/
@[simp]
theorem not_inr_covBy_inl {a : α} {b : β} : ¬inr b ⋖ inl a :=
  fun h ↦ not_inr_lt_inl h.lt

end LT

section LE

variable [LE α] [LE β]

/-- An element of the left summand is minimal in a disjoint sum exactly when it is minimal in the
summand. -/
@[simp]
theorem isMin_inl_iff {a : α} : IsMin (inl a : α ⊕ β) ↔ IsMin a := by
  simp [IsMin]

/-- An element of the left summand is maximal in a disjoint sum exactly when it is maximal in the
summand. -/
@[simp]
theorem isMax_inl_iff {a : α} : IsMax (inl a : α ⊕ β) ↔ IsMax a := by
  simp [IsMax]

/-- An element of the right summand is minimal in a disjoint sum exactly when it is minimal in the
summand. -/
@[simp]
theorem isMin_inr_iff {b : β} : IsMin (inr b : α ⊕ β) ↔ IsMin b := by
  simp [IsMin]

/-- An element of the right summand is maximal in a disjoint sum exactly when it is maximal in the
summand. -/
@[simp]
theorem isMax_inr_iff {b : β} : IsMax (inr b : α ⊕ β) ↔ IsMax b := by
  simp [IsMax]

end LE

end Disjoint

namespace Lex

section LT

variable [LT α] [LT β]

/-- The covers inside the first summand of an ordinal sum are the covers of that summand. -/
@[simp]
theorem inl_covBy_inl_iff {a b : α} : toLex (inl a : α ⊕ β) ⋖ toLex (inl b) ↔ a ⋖ b := by
  simp [CovBy, Lex.forall]

/-- The covers inside the second summand of an ordinal sum are the covers of that summand. -/
@[simp]
theorem inr_covBy_inr_iff {a b : β} : toLex (inr a : α ⊕ β) ⋖ toLex (inr b) ↔ a ⋖ b := by
  simp [CovBy, Lex.forall]

/-- In an ordinal sum no element of the first summand covers one of the second. -/
@[simp]
theorem not_inr_covBy_inl {a : α} {b : β} : ¬toLex (inr b : α ⊕ β) ⋖ toLex (inl a) :=
  fun h ↦ not_inr_lt_inl h.lt

end LT

/-- In an ordinal sum, an element of the second summand covers one of the first exactly when the
latter is maximal in the first summand and the former is minimal in the second. -/
@[simp]
theorem inl_covBy_inr_iff [Preorder α] [Preorder β] {a : α} {b : β} :
    toLex (inl a : α ⊕ β) ⋖ toLex (inr b) ↔ IsMax a ∧ IsMin b := by
  simp [CovBy, Lex.forall, isMax_iff_forall_not_lt, isMin_iff_forall_not_lt]

section LE

variable [LE α] [LE β]

/-- An element of the first summand is minimal in an ordinal sum exactly when it is minimal in the
summand. -/
@[simp]
theorem isMin_inl_iff {a : α} : IsMin (toLex (inl a : α ⊕ β)) ↔ IsMin a := by
  simp [IsMin, Lex.forall]

/-- An element of the second summand is maximal in an ordinal sum exactly when it is maximal in the
summand. -/
@[simp]
theorem isMax_inr_iff {b : β} : IsMax (toLex (inr b : α ⊕ β)) ↔ IsMax b := by
  simp [IsMax, Lex.forall]

/-- An element of the second summand is minimal in an ordinal sum exactly when the first summand is
empty and the element is minimal in the second. -/
@[simp]
theorem isMin_inr_iff {b : β} : IsMin (toLex (inr b : α ⊕ β)) ↔ IsEmpty α ∧ IsMin b := by
  simp [IsMin, Lex.forall, isEmpty_iff]

/-- An element of the first summand is maximal in an ordinal sum exactly when the second summand is
empty and the element is maximal in the first. -/
@[simp]
theorem isMax_inl_iff {a : α} : IsMax (toLex (inl a : α ⊕ β)) ↔ IsMax a ∧ IsEmpty β := by
  simp [IsMax, Lex.forall, isEmpty_iff]

end LE

end Lex

end Sum
