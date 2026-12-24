/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.BoundedOrder.Basic

/-!
# The least element is below every element, as an instance

Mathlib states some instances with the instance argument `Fact (a ≤ b)`. In an order with a least
element that fact always holds for `a = ⊥` (`TauCeti.fact_bot_le`). In particular `Set.Icc ⊥ b` is
a bounded order for every `b`, by the instance of `Mathlib.Order.LatticeIntervals`, and a complete
linear order when the ambient order is a conditionally complete linear order, by the instance of
`Mathlib.Order.CompleteLatticeIntervals`.
-/

public section

namespace TauCeti

/-- The least element is below every `b`. -/
instance fact_bot_le {α : Type*} [LE α] [OrderBot α] (b : α) : Fact (⊥ ≤ b) :=
  ⟨bot_le⟩

end TauCeti
