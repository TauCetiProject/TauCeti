/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Defs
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

## Main definitions

* `TauCeti.completeLinearOrderOfIsLUB`: the complete linear order structure on a linear order in
  which every set has a least upper bound.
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
