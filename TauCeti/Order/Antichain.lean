/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Data.Finset.Basic

/-!
# Decidable antichains on finite sets

The antichain condition on a finset is decidable whenever equality and the relation are
decidable. This permits computing finite counts of antichains.
-/

public section

namespace Finset

/-- The antichain condition on a finset is decidable for a decidable relation. -/
instance decidableIsAntichain {α : Type*} [DecidableEq α] {r : α → α → Prop}
    [DecidableRel r] (s : Finset α) : Decidable (IsAntichain r (s : Set α)) :=
  decidable_of_iff (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ r a b)
    (by simp [IsAntichain, Set.Pairwise])

end Finset
