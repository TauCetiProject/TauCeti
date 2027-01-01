/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Bounded orders

Mathlib states some instances with the instance argument `Fact (a ≤ b)`. In an order with a least
element that fact always holds for `a = ⊥` (`TauCeti.fact_bot_le`). In particular `Set.Icc ⊥ b` is
a bounded order for every `b`, by the instance of `Mathlib.Order.LatticeIntervals`, and a complete
linear order when the ambient order is a conditionally complete linear order, by the instance of
`Mathlib.Order.CompleteLatticeIntervals`.

`TauCeti.existsUnique_bot_between_top_split` partitions a nontrivial bounded partial order
into the bottom, the elements strictly between the bounds, and two cases at the top.
-/

public section

namespace TauCeti

/-- The least element is below every `b`. -/
instance fact_bot_le {α : Type*} [LE α] [OrderBot α] (b : α) : Fact (⊥ ≤ b) :=
  ⟨bot_le⟩

/-- If `u` implies `w = ⊤`, exactly one of four cases holds, in order:
`w = ⊥`, `⊥ < w < ⊤`, `w = ⊤` and `u` fails, or `u` holds. -/
theorem existsUnique_bot_between_top_split {α : Type*} [PartialOrder α] [BoundedOrder α]
    [Nontrivial α] (w : α) (u : Prop) (hu : u → w = ⊤) :
    ∃! i : Fin 4, ![w = ⊥, ⊥ < w ∧ w < ⊤, w = ⊤ ∧ ¬u, u] i := by
  by_cases h : u
  · refine ⟨3, h, ?_⟩
    intro i
    fin_cases i <;> simp [hu h, h]
  rcases eq_or_ne w ⊥ with hz | hz
  · refine ⟨0, hz, ?_⟩
    intro i
    fin_cases i <;> simp [hz, h]
  rcases eq_or_lt_of_le (le_top : w ≤ ⊤) with ht | ht
  · refine ⟨2, ⟨ht, h⟩, ?_⟩
    intro i
    fin_cases i <;> simp [ht, h]
  · refine ⟨1, ⟨bot_lt_iff_ne_bot.mpr hz, ht⟩, ?_⟩
    intro i
    fin_cases i <;> simp [hz, ht.ne, h]

end TauCeti
