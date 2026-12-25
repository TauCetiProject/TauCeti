/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Intersection graphs

The *intersection graph* of a family of sets `I : V → Set α` joins two distinct indices when their
sets meet.

## Main definitions

* `SimpleGraph.intersectionGraph I`: the intersection graph of a family of sets.

## Main results

* `SimpleGraph.intersectionGraph_adj`: adjacency in the intersection graph.
* `SimpleGraph.compl_intersectionGraph_adj`: adjacency in its complement, by disjoint sets.
-/

public section

namespace SimpleGraph

variable {V α : Type*} {I : V → Set α}

/-- The *intersection graph* of a family of sets `I : V → Set α`: two distinct indices are adjacent
when their sets meet. -/
def intersectionGraph (I : V → Set α) : SimpleGraph V :=
  fromRel fun u v ↦ (I u ∩ I v).Nonempty

/-- Two indices are adjacent in the intersection graph exactly when they are distinct and their
sets meet. -/
@[simp]
theorem intersectionGraph_adj {u v : V} :
    (intersectionGraph I).Adj u v ↔ u ≠ v ∧ (I u ∩ I v).Nonempty := by
  rw [intersectionGraph, fromRel_adj, Set.inter_comm (I v), or_self]

/-- Two distinct indices are adjacent in the complement of an intersection graph exactly when
their sets are disjoint. -/
theorem compl_intersectionGraph_adj {u v : V} :
    (intersectionGraph I)ᶜ.Adj u v ↔ u ≠ v ∧ Disjoint (I u) (I v) := by
  rw [compl_adj, intersectionGraph_adj, Set.disjoint_iff_inter_eq_empty,
    ← Set.not_nonempty_iff_eq_empty]
  exact and_congr_right fun h ↦ by simp [h]

end SimpleGraph
