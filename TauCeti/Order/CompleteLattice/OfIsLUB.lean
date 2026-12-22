/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Heyting.Basic

/-!
# Complete linear orders from least upper bounds

A linear order in which every set, including the empty set and the whole order, has a least upper
bound is a complete linear order with the same order. Mathlib's `completeLatticeOfSup` builds a
complete lattice from such suprema, but with binary suprema `sSup {a, b}` that are not
definitionally the `max` of the linear order; the construction here keeps the lattice operations
of the linear order and only adds `sSup` and `sInf`, so that the order, `max` and `min` of the
resulting `CompleteLinearOrder` are those of the given `LinearOrder`.

This lets statements about complete linear orders, such as the identification of a complete
linear order with the Dedekind completion of an order-dense subset, be applied to an order that
is only known to have all least upper bounds, for instance a quotient order whose suprema are
computed by hand.

Adjoining a top and a bottom element completes an order in which only the nonempty sets that are
bounded above have least upper bounds: then every set of `WithBot (WithTop α)` has one. Mathlib
records this as the instance `WithBot.WithTop.completeLinearOrder` for a
`ConditionallyCompleteLinearOrder`; the statements here assume only the existence of the least
upper bounds, so that together with `TauCeti.completeLinearOrderOfIsLUB` they apply to an order
without a lattice structure.

## Main definitions and results

* `TauCeti.completeLinearOrderOfIsLUB`: the complete linear order structure on a linear order in
  which every set has a least upper bound.
* `WithTop.exists_isLUB`, `WithBot.exists_isLUB` and `WithBot.WithTop.exists_isLUB`: least upper
  bounds in `WithTop α`, `WithBot α` and `WithBot (WithTop α)` from least upper bounds in `α`.
-/

public section

open Set

namespace TauCeti

/-- A linear order in which every set has a least upper bound is a complete linear order, with the
same order: `sSup s` is a chosen least upper bound of `s`, and `sInf s` a chosen least upper
bound of `lowerBounds s`, i.e. a greatest lower bound of `s`. In particular it has a least and a
greatest element, the least upper bounds of `∅` and of the whole order. -/
noncomputable abbrev completeLinearOrderOfIsLUB (α : Type*) [LinearOrder α]
    (h : ∀ s : Set α, ∃ a, IsLUB s a) : CompleteLinearOrder α :=
  letI : CompleteLattice α :=
    { LinearOrder.toLattice with
      sSup s := Classical.choose (h s)
      isLUB_sSup s := Classical.choose_spec (h s)
      sInf s := Classical.choose (h (lowerBounds s))
      isGLB_sInf s := isLUB_lowerBounds.1 (Classical.choose_spec (h (lowerBounds s)))
      top := Classical.choose (h univ)
      le_top _ := (Classical.choose_spec (h univ)).1 (mem_univ _)
      bot := Classical.choose (h ∅)
      bot_le _ := (Classical.choose_spec (h ∅)).2 (by simp) }
  { this, ‹LinearOrder α›, LinearOrder.toBiheytingAlgebra α with }

end TauCeti

/-! ### Least upper bounds after adjoining a top and a bottom element -/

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
