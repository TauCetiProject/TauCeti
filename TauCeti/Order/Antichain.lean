/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Data.Finset.Pairwise

/-!
# Decidable antichains on finite sets

The antichain condition on a finset is decidable whenever equality and the relation are
decidable. This permits computing finite counts of antichains.
-/

public section

namespace Finset

/-- The antichain condition on a finset is decidable for a decidable relation. -/
instance decidableIsAntichain {α : Type*} [DecidableEq α] {r : α → α → Prop}
    [DecidableRel r] (s : Finset α) : Decidable (IsAntichain r (s : Set α)) := by
  haveI : DecidableRel rᶜ := fun a b ↦ inferInstanceAs (Decidable (¬ r a b))
  -- `IsAntichain r` is defined as `Set.Pairwise rᶜ`, so reuse the finset pairwise instance.
  exact inferInstanceAs (Decidable ((s : Set α).Pairwise rᶜ))

end Finset
