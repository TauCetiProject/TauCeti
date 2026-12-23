/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

/-!
# Least upper bounds after adjoining a top and a bottom element

Adjoining a top and a bottom element completes an order in which only the nonempty sets that are
bounded above have least upper bounds: then every set of `WithBot (WithTop α)` has one. Mathlib
records this as the instance `WithBot.WithTop.completeLinearOrder` for a
`ConditionallyCompleteLinearOrder`; the statements here assume only the existence of the least
upper bounds, so that together with `TauCeti.completeLinearOrderOfIsLUB` they apply to an order
without a lattice structure.

## Main results

* `WithTop.exists_isLUB`, `WithBot.exists_isLUB` and `WithBot.WithTop.exists_isLUB`: least upper
  bounds in `WithTop α`, `WithBot α` and `WithBot (WithTop α)` from least upper bounds in `α`.
-/

public section

namespace WithTop

variable {α : Type*} [Preorder α]

/-- If every nonempty set of `α` that is bounded above has a least upper bound, then every
nonempty set of `WithTop α` has a least upper bound. -/
theorem exists_isLUB (h : ∀ s : Set α, s.Nonempty → BddAbove s → ∃ a, IsLUB s a)
    {s : Set (WithTop α)} (hs : s.Nonempty) : ∃ a, IsLUB s a := by
  by_cases htop : ⊤ ∈ s ∨ ¬BddAbove ((↑) ⁻¹' s : Set α)
  · exact ⟨⊤, isLUB_top_iff.2 htop⟩
  push Not at htop
  obtain ⟨x, hx⟩ := hs
  induction x with
  | top => exact absurd hx htop.1
  | coe b =>
    obtain ⟨a, ha⟩ := h _ ⟨b, hx⟩ htop.2
    exact ⟨a, isLUB_coe_iff.2 ⟨htop.1, ha⟩⟩

end WithTop

namespace WithBot

variable {α : Type*} [Preorder α]

/-- If every nonempty set of `α` has a least upper bound, then every set of `WithBot α`, including
the empty set, has a least upper bound. -/
theorem exists_isLUB (h : ∀ s : Set α, s.Nonempty → ∃ a, IsLUB s a) (s : Set (WithBot α)) :
    ∃ a, IsLUB s a := by
  by_cases hbot : s ⊆ {⊥}
  · exact ⟨⊥, isLUB_bot_iff.2 hbot⟩
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hbot
  induction x with
  | bot => exact absurd rfl hx'
  | coe b =>
    obtain ⟨a, ha⟩ := h (((↑) : α → WithBot α) ⁻¹' s) ⟨b, hx⟩
    exact ⟨a, isLUB_coe_iff.2 ⟨hbot, ha⟩⟩

/-- If every nonempty set of `α` that is bounded above has a least upper bound, then every set of
`WithBot (WithTop α)` has a least upper bound. -/
theorem WithTop.exists_isLUB (h : ∀ s : Set α, s.Nonempty → BddAbove s → ∃ a, IsLUB s a)
    (s : Set (WithBot (WithTop α))) : ∃ a, IsLUB s a :=
  WithBot.exists_isLUB (fun _ ↦ _root_.WithTop.exists_isLUB h) s

end WithBot
