/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
public import TauCeti.Combinatorics.SimpleGraph.CutMinimal.Basic
public import TauCeti.Combinatorics.SimpleGraph.OddTriple

/-!
# Cut-minimal graphs on at most four vertices

Small-graph clique-freeness and odd-triple counting corollaries for cut-minimal graphs on at most
four vertices. By `SimpleGraph.IsCutMinimal.degree_le_one_of_card_le_four` (the four-vertex
cut-minimal graph classification of Kozlov, §2.2: every vertex has degree at most `1`, so the graph
is a matching), such a graph is `3`-clique-free and its odd-triple count follows as a consequence:

* `SimpleGraph.IsCutMinimal.cliqueFree_three_of_card_le_four`: every cut-minimal graph on at most
  four vertices is `3`-clique-free.
* `SimpleGraph.IsCutMinimal.card_oddTripleFinset_of_card_le_four`: on at most four vertices, a
  cut-minimal graph has `(Fintype.card V - 2) * #G.edgeFinset` odd triples, as a consequence of
  the degree-`1` matching structure and `SimpleGraph.card_oddTripleFinset_of_degree_le_one`.

## References

* D. N. Kozlov, *The first Cheeger constant of a simplex*, arXiv:1610.07136v2, Section 2.2
  (classification of cut-minimal graphs on at most four vertices as matchings and the resulting
  odd-triple count).
-/

public section

open scoped Finset

namespace SimpleGraph

variable {V : Type*}

/-- On at most four vertices, every cut-minimal graph is `3`-clique-free. -/
theorem IsCutMinimal.cliqueFree_three_of_card_le_four [Fintype V] {G : SimpleGraph V}
    (hG : G.IsCutMinimal) (hV : Fintype.card V ≤ 4) :
    G.CliqueFree 3 := by
  classical
  exact G.cliqueFree_add_two_of_degree_le fun v ↦ hG.degree_le_one_of_card_le_four hV v

/-- On a vertex type of size at most four, a cut-minimal graph has
`(Fintype.card V - 2) * #G.edgeFinset` odd triples. -/
theorem IsCutMinimal.card_oddTripleFinset_of_card_le_four [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hG : G.IsCutMinimal) (hV : Fintype.card V ≤ 4) :
    #G.oddTripleFinset = (Fintype.card V - 2) * #G.edgeFinset :=
  G.card_oddTripleFinset_of_degree_le_one fun v ↦ hG.degree_le_one_of_card_le_four hV v

end SimpleGraph
