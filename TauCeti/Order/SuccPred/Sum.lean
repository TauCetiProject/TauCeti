/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sum.Order
public import Mathlib.Order.SuccPred.Basic

/-!
# Successors and predecessors in lexicographic sums

In the lexicographic sum `α ⊕ₗ β`, every element of `α` lies below every element of `β`. When `α`
has no maximal element, the successor of an element of either summand is its successor inside that
summand, so `α ⊕ₗ β` is a successor order. Dually, when `β` has no minimal element, `α ⊕ₗ β` is a
predecessor order with predecessors computed inside the summands. For example `ℤ ⊕ₗ ℤ`, two copies
of the integers one after the other, is a successor and predecessor order without endpoints that is
not isomorphic to `ℤ`.
-/

public section

namespace Sum.Lex

open Order

variable {α β : Type*} [Preorder α] [Preorder β]

section Succ

variable [SuccOrder α] [SuccOrder β] [NoMaxOrder α]

/-- When `α` has no maximal element, successors in `α ⊕ₗ β` are computed inside the summands. -/
instance succOrder : SuccOrder (α ⊕ₗ β) where
  succ x := toLex (Sum.map succ succ (ofLex x))
  le_succ := by simp [le_succ]
  max_of_succ_le {x} h := by
    cases x with | h x => ?_
    rcases x with a | b
    · -- `succ a ≤ a` would make `a` maximal in `α`
      simp at h
    · -- `succ b ≤ b` makes `b` maximal in `β`, and every element of `α` lies below `inr b`
      have hb : IsMax b := by simpa using h
      intro y hy
      cases y with | h y => ?_
      rcases y with a | c
      · exact inl_le_inr a b
      · exact inr_le_inr_iff.mpr (hb (inr_le_inr_iff.mp hy))
  succ_le_of_lt {x y} h := by
    cases x with | h x => ?_
    cases y with | h y => ?_
    rcases x with a | b <;> rcases y with c | c <;> simp_all [succ_le_of_lt]

/-- The successor of an element of the left summand is its successor there. -/
@[simp]
theorem succ_inl (a : α) : succ (toLex (inl a : α ⊕ β)) = toLex (inl (succ a)) := (rfl)

/-- The successor of an element of the right summand is its successor there. -/
@[simp]
theorem succ_inr (b : β) : succ (toLex (inr b : α ⊕ β)) = toLex (inr (succ b)) := (rfl)

end Succ

section Pred

variable [PredOrder α] [PredOrder β] [NoMinOrder β]

/-- When `β` has no minimal element, predecessors in `α ⊕ₗ β` are computed inside the summands. -/
instance predOrder : PredOrder (α ⊕ₗ β) where
  pred x := toLex (Sum.map pred pred (ofLex x))
  pred_le := by simp [pred_le]
  min_of_le_pred {x} h := by
    cases x with | h x => ?_
    rcases x with a | b
    · -- `a ≤ pred a` makes `a` minimal in `α`, and every element of `β` lies above `inl a`
      have ha : IsMin a := by simpa using h
      intro y hy
      cases y with | h y => ?_
      rcases y with c | b
      · exact inl_le_inl_iff.mpr (ha (inl_le_inl_iff.mp hy))
      · exact inl_le_inr a b
    · -- `b ≤ pred b` would make `b` minimal in `β`
      simp at h
  le_pred_of_lt {x y} h := by
    cases x with | h x => ?_
    cases y with | h y => ?_
    rcases x with a | b <;> rcases y with c | c <;> simp_all [le_pred_of_lt]

/-- The predecessor of an element of the left summand is its predecessor there. -/
@[simp]
theorem pred_inl (a : α) : pred (toLex (inl a : α ⊕ β)) = toLex (inl (pred a)) := (rfl)

/-- The predecessor of an element of the right summand is its predecessor there. -/
@[simp]
theorem pred_inr (b : β) : pred (toLex (inr b : α ⊕ β)) = toLex (inr (pred b)) := (rfl)

end Pred

end Sum.Lex
