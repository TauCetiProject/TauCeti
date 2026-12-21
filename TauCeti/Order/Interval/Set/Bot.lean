/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.LatticeIntervals

/-!
# The interval `[⊥, b]` as a bounded order

Mathlib gives `Set.Icc a b` a least and a greatest element, and the structure of a complete linear
order when the ambient order is conditionally complete, from the instance argument `Fact (a ≤ b)`.
In an order with a least element that fact always holds for `a = ⊥` (`fact_bot_le`), so that
`Set.Icc ⊥ b` has these structures for every `b` with no further argument.
-/

public section

/-- The least element is below every `b`, so that `Set.Icc ⊥ b` is a bounded order. -/
instance fact_bot_le {α : Type*} [LE α] [OrderBot α] (b : α) : Fact (⊥ ≤ b) :=
  ⟨bot_le⟩
