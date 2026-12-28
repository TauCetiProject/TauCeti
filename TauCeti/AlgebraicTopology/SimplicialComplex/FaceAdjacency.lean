/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
import Mathlib.Tactic.TypeStar
import TauCeti.Combinatorics.SimpleGraph.Johnson.Basic

/-!
# Face adjacency in an abstract simplicial complex

The face adjacency graph on the `n`-cells is the induced subgraph of the Johnson graph on the
`(n + 1)`-element vertex sets that are faces. Adjacent cells have exactly `n` common vertices.
For a finite family of equicardinal faces, this is the adjacency rule of `Finset.facetGraph`.
-/

public section

namespace AbstractSimplicialComplex

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The graph on the `n`-cells of `K` whose adjacent cells have exactly `n` common vertices. -/
def faceAdjacencyGraph (K : AbstractSimplicialComplex ι) (n : ℕ) :
    SimpleGraph (RealizationCell K n) :=
  (TauCeti.johnsonGraph ι (n + 1)).comap fun c ↦ ⟨c.val.val, c.property⟩

/-- Adjacency is detected by the cardinality of the intersection of the vertex sets. -/
@[simp, grind =]
theorem faceAdjacencyGraph_adj (K : AbstractSimplicialComplex ι) (n : ℕ)
    (a b : RealizationCell K n) :
    (K.faceAdjacencyGraph n).Adj a b ↔ (a.val.val ∩ b.val.val).card = n := by
  rw [faceAdjacencyGraph, SimpleGraph.comap_adj, TauCeti.johnsonGraph_adj,
    Nat.add_right_cancel_iff]
  refine and_iff_right_of_imp fun hcard heq ↦ ?_
  have hab := congrArg (Subtype.val : {s : Finset ι | s.card = n + 1} → Finset ι) heq
  rw [hab, inter_self, b.property] at hcard
  exact Nat.succ_ne_self n hcard

/-- Adjacency in the face adjacency graph is decidable when equality on vertices is decidable. -/
instance (K : AbstractSimplicialComplex ι) (n : ℕ) : DecidableRel (K.faceAdjacencyGraph n).Adj :=
  fun a b ↦ decidable_of_iff' _ (faceAdjacencyGraph_adj K n a b)

/-- In dimension one, two distinct edges are adjacent exactly when they share a vertex. -/
theorem faceAdjacencyGraph_one_adj (K : AbstractSimplicialComplex ι)
    (a b : RealizationCell K 1) :
    (K.faceAdjacencyGraph 1).Adj a b ↔ a ≠ b ∧ (a.val.val ∩ b.val.val).Nonempty := by
  rw [faceAdjacencyGraph, SimpleGraph.comap_adj, TauCeti.johnsonGraph_two_adj]
  simp only [ne_eq, Subtype.ext_iff]

end AbstractSimplicialComplex
