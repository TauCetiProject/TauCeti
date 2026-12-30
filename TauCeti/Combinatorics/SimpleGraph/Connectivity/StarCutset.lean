/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Star cutsets

A star cutset (`SimpleGraph.IsStarCutset`) has a centre adjacent to every other vertex of the
cutset. Deleting the cutset leaves at least two connected components. By
`SimpleGraph.isStarCutset_singleton_iff`, a singleton qualifies precisely when its deletion
leaves two vertices with no path between them.

## References

* V. Chvátal, *Star-cutsets and perfect graphs* (1985).
* V. Chvátal and N. Sbihi, *Bull-free Berge graphs are perfect*, The Results, for the definition.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A *star cutset* has a vertex adjacent to all its other vertices, and its deletion leaves
at least two connected components. -/
def IsStarCutset (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ s ∈ S, ∀ x ∈ S, x ≠ s → G.Adj s x) ∧ ¬(G.induce Sᶜ).Preconnected

/-- A star cutset has a centre in the set and leaves two vertices with no path between them. -/
theorem isStarCutset_def {S : Set V} :
    G.IsStarCutset S ↔
      (∃ s ∈ S, ∀ x ∈ S, x ≠ s → G.Adj s x) ∧ ¬(G.induce Sᶜ).Preconnected :=
  Iff.rfl

/-- A singleton is a star cutset exactly when deleting its vertex leaves at least two
connected components. -/
@[simp]
theorem isStarCutset_singleton_iff {v : V} :
    G.IsStarCutset {v} ↔ ¬(G.induce {v}ᶜ).Preconnected := by
  simp [isStarCutset_def]

end SimpleGraph
