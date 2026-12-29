/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Combinatorics.SimpleGraph.Clique
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# The number of triangles of a finite graph

`SimpleGraph.triangleCount G` is the number of triangles of a finite graph `G`, counted as its
three-element cliques: an unordered triple of pairwise adjacent vertices is one triangle, so there
is no factor six from orderings. It is the count whose law under the binomial random graph is
approximated by normal and Poisson laws.

## Main results

* `SimpleGraph.triangleCount_eq_card_cliqueFinset`: the count is the number of `3`-cliques, for
  any decidability instances;
* `SimpleGraph.triangleCount_eq_zero_iff`, `SimpleGraph.triangleCount_pos_iff`: the count vanishes
  exactly when the graph is triangle-free;
* `SimpleGraph.triangleCount_eq_sum_indicator`: the count is the sum over all three-element sets
  of vertices of the indicator that the set is a clique;
* `SimpleGraph.triangleCount_top`: the complete graph on `n` vertices has `n.choose 3` triangles.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- The number of triangles of a finite graph, counted as three-element cliques. -/
noncomputable def triangleCount (G : SimpleGraph V) : ℕ := by
  classical
  exact (G.cliqueFinset 3).card

/-- The number of triangles is the number of `3`-cliques. -/
theorem triangleCount_eq_card_cliqueFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.triangleCount = #(G.cliqueFinset 3) := by
  rw [triangleCount]
  -- the definition uses the classical decidability instances
  congr!

/-- A finite graph has no triangles exactly when it is triangle-free. -/
@[simp]
theorem triangleCount_eq_zero_iff {G : SimpleGraph V} : G.triangleCount = 0 ↔ G.CliqueFree 3 := by
  classical
  rw [triangleCount_eq_card_cliqueFinset, card_eq_zero, cliqueFinset_eq_empty_iff]

/-- A finite graph has a triangle exactly when it is not triangle-free. -/
theorem triangleCount_pos_iff {G : SimpleGraph V} : 0 < G.triangleCount ↔ ¬G.CliqueFree 3 := by
  rw [Nat.pos_iff_ne_zero, Ne, triangleCount_eq_zero_iff]

/-- The number of triangles is the sum over the three-element sets of vertices of the indicator
that the set is a clique. -/
theorem triangleCount_eq_sum_indicator (G : SimpleGraph V) {R : Type*} [AddCommMonoidWithOne R] :
    (G.triangleCount : R) =
      ∑ s ∈ (univ : Finset V).powersetCard 3,
        {H : SimpleGraph V | H.IsClique (s : Set V)}.indicator 1 G := by
  classical
  rw [triangleCount_eq_card_cliqueFinset, ← nsmul_one, ← sum_powersetCard_ite_isClique]
  exact sum_congr rfl fun s _ ↦ by simp [Set.indicator_apply]

/-- Every three vertices of the complete graph form a triangle. -/
@[simp]
theorem triangleCount_top : (⊤ : SimpleGraph V).triangleCount = (Fintype.card V).choose 3 := by
  have h := (⊤ : SimpleGraph V).triangleCount_eq_sum_indicator (R := ℕ)
  simpa [Set.indicator_apply, IsClique.top] using h

end SimpleGraph
