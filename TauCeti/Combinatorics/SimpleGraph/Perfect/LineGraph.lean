/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Line graphs of bipartite graphs are perfect

Each finite induced subgraph of the line graph of a bipartite graph is the line graph of a
finite bipartite graph. Its chromatic number and clique number both equal the maximum degree
of that graph, by Kőnig's theorem (`SimpleGraph.IsBipartite.chromaticIndex_eq_maxDegree`)
and the description of cliques as stars. Thus this basic class in the decomposition of Berge
graphs consists of perfect graphs.

In particular Kőnig's edge-colouring criterion holds for a bipartite graph with finitely
many edges regardless of the number of isolated vertices.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229, p. 53.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The line graph of every bipartite graph is perfect, with no finiteness assumption. -/
theorem IsBipartite.isPerfect_lineGraph (hG : G.IsBipartite) : G.lineGraph.IsPerfect := by
  classical
  rw [isPerfect_def]
  intro s
  obtain ⟨n, B, hb, ⟨e⟩⟩ := isLineGraphOfBipartite_def.mp <|
    hG.isLineGraphOfBipartite_of_isIndContained
      (Embedding.induce (s : Set G.edgeSet)).isIndContained
  rw [chromaticNumber_congr e, cliqueNum_congr e,
    (hb.cliqueFree (by decide : 2 < 3)).cliqueNum_lineGraph_eq_maxDegree]
  exact hb.chromaticIndex_eq_maxDegree

/-- Every graph isomorphic to the line graph of a finite bipartite graph is perfect. -/
theorem IsLineGraphOfBipartite.isPerfect (hG : G.IsLineGraphOfBipartite) : G.IsPerfect := by
  obtain ⟨_, _, hb, ⟨e⟩⟩ := isLineGraphOfBipartite_def.mp hG
  exact e.isPerfect_iff.mpr hb.isPerfect_lineGraph

/-- **Kőnig's edge-colouring theorem for finite edge sets.** A bipartite graph with finitely
many edges admits a proper edge-colouring by `k` colours exactly when every vertex is incident
to at most `k` edges. The vertex type may be infinite. -/
theorem IsBipartite.edgeColorable_iff_forall_ncard_incidenceSet_le [Finite G.edgeSet]
    (hG : G.IsBipartite) {k : ℕ} :
    G.EdgeColorable k ↔ ∀ v, (G.incidenceSet v).ncard ≤ k := by
  rw [EdgeColorable, ← chromaticNumber_le_iff_colorable,
    hG.isPerfect_lineGraph.chromaticNumber_eq_cliqueNum, Nat.cast_le]
  exact (hG.cliqueFree (by decide : 2 < 3)).cliqueNum_lineGraph_le_iff

end SimpleGraph
