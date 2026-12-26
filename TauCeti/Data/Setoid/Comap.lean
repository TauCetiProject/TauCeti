/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Basic

/-!
# Pulling back equivalence relations along a surjection

A surjection `f : α → β` lets the equivalence relations on `β` be compared on `α`. Mathlib's
`Setoid.comap_monotone` and `Setoid.comap_injective` say that `Setoid.comap f` preserves the order
and is injective. It also reflects the order, so it embeds the lattice `Setoid β` into `Setoid α`.

## Main results

* `Setoid.comap_le_comap_iff_of_surjective`: pulling back along a surjection preserves and reflects
  the order.
-/

public section

namespace Setoid

/-- Pulling back equivalence relations along a surjection preserves and reflects their order. -/
theorem comap_le_comap_iff_of_surjective {α β : Type*} {f : α → β} (hf : Function.Surjective f)
    {r t : Setoid β} : r.comap f ≤ t.comap f ↔ r ≤ t := by
  simp only [le_def, comap_rel, hf.forall₂]

end Setoid
