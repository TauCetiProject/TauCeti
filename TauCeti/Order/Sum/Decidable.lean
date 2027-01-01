/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sum.Order

/-!
# Decidability of the order on a disjoint sum

The relations `≤` and `<` on a disjoint sum `α ⊕ β` are decidable when they are decidable on both
summands. For the lexicographic sum `α ⊕ₗ β` of linear orders this is part of Mathlib's linear
order. With these instances `decide` proves statements about disjoint sums of small finite orders.
-/

public section

namespace Sum

variable {α β : Type*}

/-- The relation `≤` on a disjoint sum is decidable if it is decidable on both summands. -/
instance instDecidableLE [LE α] [LE β] [DecidableLE α] [DecidableLE β] : DecidableLE (α ⊕ β) :=
  inferInstanceAs (DecidableRel (LiftRel (· ≤ ·) (· ≤ ·)))

/-- The relation `<` on a disjoint sum is decidable if it is decidable on both summands. -/
instance instDecidableLT [LT α] [LT β] [DecidableLT α] [DecidableLT β] : DecidableLT (α ⊕ β) :=
  inferInstanceAs (DecidableRel (LiftRel (· < ·) (· < ·)))

end Sum
