/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Odd components and graph isomorphisms

Mathlib's `SimpleGraph.oddComponents` is the set of connected components of odd size. An
isomorphism of graphs matches up their connected components together with their supports, so it
preserves the number of odd components. This is how a count of odd components, such as the one in
Tutte's condition, is transported between a graph built by deleting vertices and an isomorphic
copy of it.

## Main results

* `SimpleGraph.Iso.ncard_oddComponents_eq`: isomorphic graphs have the same number of odd
  components.
-/

public section

open Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- Isomorphic graphs have the same number of odd components. -/
theorem Iso.ncard_oddComponents_eq (φ : G ≃g G') :
    G.oddComponents.ncard = G'.oddComponents.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (φ.connectedComponentEquiv.subtypeEquiv fun C ↦ ?_)
  simp only [oddComponents, mem_ofPred_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (ConnectedComponent.isoEquivSupp φ C)]

end SimpleGraph
