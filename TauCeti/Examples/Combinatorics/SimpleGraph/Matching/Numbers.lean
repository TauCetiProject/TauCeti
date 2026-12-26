/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
public import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
public import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers

/-!
# Matching, edge cover, independence and vertex cover numbers of small graphs

This file evaluates `ν(G) = G.matchingNum`, `ρ(G) = G.edgeCoverNum`, `α(G) = G.indepNum` and
`τ(G) = G.vertexCoverNum` on particular small graphs, from the closed forms for the standard
families in `TauCeti.Combinatorics.SimpleGraph.Matching.Numbers`, and checks Kőnig's edge cover
theorem `α = ρ` on some of them.

* **The Petersen graph.** `ν + ρ = 5 + 5` and `α + τ = 4 + 6` are both the number `10` of vertices.
* **Degenerate cases.** On the empty vertex type all four numbers are `0`. The graph on three
  vertices with one edge and one isolated vertex has `ν = τ = 1`, `α = 2` and `ρ = ⊤`, so the
  hypothesis of Gallai's identity `SimpleGraph.matchingNum_add_edgeCoverNum` that every vertex has
  a neighbour cannot be dropped.
* **Kőnig's edge cover theorem.** `α = ρ = 3` for `K_(1,3)`, the `6`-cycle and `K_(2,3)`, while
  the triangle, which is not bipartite, has `α = 1` and `ρ = 2`.
* **Maximal and maximum matchings differ.** In the path `a b c d`, the middle edge `bc` is a
  maximal matching, as no edge can be added to it, but the matching number is `2`.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI/UvA, version of
  March 23, 2017: §3.1, Theorem 3.1, p. 39 (Gallai's identities), Corollary 3.3a, p. 42 (Kőnig's
  edge cover theorem).
-/

public section

open SimpleGraph Set

namespace TauCeti.Examples.MatchingNumber

/-! ### The Petersen graph -/

/-- The values `5 + 5 = 10` and `4 + 6 = 10` of Gallai's identities on the Petersen graph. Here
`ν = 5` and `α = 4` are computed directly, while `ρ = 5` and `τ = 6` were derived from the
identities, so this records the values rather than testing the identities. -/
example : petersenGraph.matchingNum + petersenGraph.edgeCoverNum = 10 ∧
    (petersenGraph.indepNum : ℕ∞) + petersenGraph.vertexCoverNum = 10 := by
  rw [matchingNum_petersenGraph, edgeCoverNum_petersenGraph, indepNum_petersenGraph,
    vertexCoverNum_petersenGraph]
  exact ⟨by norm_cast, by norm_cast⟩

/-! ### Degenerate cases -/

/-- On the empty vertex type, the only matching is empty and the empty set of edges meets every
vertex, so all four numbers vanish. -/
example {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.matchingNum = 0 ∧ G.edgeCoverNum = 0 ∧ G.indepNum = 0 ∧ G.vertexCoverNum = 0 := by
  simp

/-- One edge `01` on the vertices `0, 1, 2`, so that `2` is isolated. -/
abbrev edgeWithIsolated : SimpleGraph (Fin 3) := edge 0 1

/-- The vertex `2` is isolated in `edgeWithIsolated`. -/
theorem not_adj_edgeWithIsolated (w : Fin 3) : ¬edgeWithIsolated.Adj 2 w := by
  simp [edge_adj]

/-- With an isolated vertex there is no edge cover. -/
example : edgeWithIsolated.edgeCoverNum = ⊤ :=
  edgeCoverNum_eq_top_of_forall_not_adj not_adj_edgeWithIsolated

/-- One edge and an isolated vertex: `ν = τ = 1` and `α = 2`. -/
example : edgeWithIsolated.matchingNum = 1 ∧ edgeWithIsolated.vertexCoverNum = 1 ∧
    edgeWithIsolated.indepNum = 2 := by
  have hadj : edgeWithIsolated.Adj 0 1 := by simp [edge_adj]
  have hτ : edgeWithIsolated.vertexCoverNum ≤ 1 := by
    have hcover : edgeWithIsolated.IsVertexCover {0} := fun x y hxy ↦ by
      rw [edge_adj] at hxy
      rcases hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;> simp
    simpa using hcover.vertexCoverNum_le
  have hν : 1 ≤ edgeWithIsolated.matchingNum :=
    one_le_matchingNum_iff.2 (ne_bot_iff_exists_adj.2 ⟨_, _, hadj⟩)
  have hντ := edgeWithIsolated.matchingNum_le_vertexCoverNum
  have hν1 : edgeWithIsolated.matchingNum = 1 := le_antisymm (hντ.trans hτ) hν
  have hτ1 : edgeWithIsolated.vertexCoverNum = 1 := le_antisymm hτ (hν.trans hντ)
  refine ⟨hν1, hτ1, ?_⟩
  have h := edgeWithIsolated.indepNum_add_vertexCoverNum_eq_enatCard
  rw [hτ1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  norm_cast at h
  omega

/-- The hypothesis of Gallai's identity `ν + ρ = n` that every vertex has a neighbour is needed:
one edge and an isolated vertex give `1 + ⊤ = ⊤`, not `3`. -/
example : edgeWithIsolated.matchingNum + edgeWithIsolated.edgeCoverNum ≠ 3 := by
  rw [edgeCoverNum_eq_top_of_forall_not_adj not_adj_edgeWithIsolated, add_top]
  decide

/-! ### Kőnig's edge cover theorem on small graphs -/

/-- `K_(1,3)`: `ν = τ = 1` and `α = ρ = 3`. -/
example : (starGraph (0 : Fin 4)).matchingNum = 1 ∧ (starGraph (0 : Fin 4)).vertexCoverNum = 1 ∧
    (starGraph (0 : Fin 4)).indepNum = 3 ∧ (starGraph (0 : Fin 4)).edgeCoverNum = 3 := by
  refine ⟨matchingNum_starGraph _, vertexCoverNum_starGraph _, ?_, ?_⟩
  · rw [indepNum_starGraph, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [edgeCoverNum_starGraph, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast

/-- The `6`-cycle: `α = ρ = 3`. -/
example : (cycleGraph 6).indepNum = 3 ∧ (cycleGraph 6).edgeCoverNum = 3 :=
  ⟨indepNum_cycleGraph (by decide), edgeCoverNum_cycleGraph (by decide)⟩

/-- `K_(2,3)`: `α = ρ = 3`. -/
example : (completeBipartiteGraph (Fin 2) (Fin 3)).indepNum = 3 ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).edgeCoverNum = 3 := by
  refine ⟨?_, ?_⟩
  · rw [indepNum_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin,
      max_eq_right (by decide)]
  · rw [edgeCoverNum_completeBipartiteGraph, ENat.card_eq_coe_fintype_card,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin]
    norm_cast

/-- The triangle: `ν = α = 1` and `τ = ρ = 2`. -/
example : (cycleGraph 3).matchingNum = 1 ∧ (cycleGraph 3).indepNum = 1 ∧
    (cycleGraph 3).vertexCoverNum = 2 ∧ (cycleGraph 3).edgeCoverNum = 2 :=
  ⟨matchingNum_cycleGraph 3, indepNum_cycleGraph (by decide), vertexCoverNum_cycleGraph (by decide),
    edgeCoverNum_cycleGraph (by decide)⟩

/-- Bipartiteness is needed in Kőnig's edge cover theorem: the triangle has `α ≠ ρ`. -/
example : ((cycleGraph 3).indepNum : ℕ∞) ≠ (cycleGraph 3).edgeCoverNum := by
  rw [indepNum_cycleGraph (by decide), edgeCoverNum_cycleGraph (by decide)]
  decide

/-! ### Maximal and maximum matchings -/

/-- In the path `0 1 2 3`, the matching formed by the middle edge `12` is maximal, since its
vertices cover every edge, but it is not a maximum matching, since the matching number is `2`. -/
example (h : (pathGraph 4).Adj 1 2) :
    Maximal Subgraph.IsMatching ((pathGraph 4).subgraphOfAdj h) ∧
      ¬((pathGraph 4).subgraphOfAdj h).IsMaximumMatching := by
  refine ⟨Subgraph.maximal_isMatching_iff.2 ⟨.subgraphOfAdj h, ?_⟩, fun hmax ↦ ?_⟩
  · rw [subgraphOfAdj_verts]
    intro u v huv
    rw [pathGraph_adj] at huv
    simp only [mem_insert_iff, mem_singleton_iff, Fin.ext_iff]
    simp only [Fin.isValue, Fin.val_one, Fin.val_two]
    omega
  · have hcard := Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.1 hmax
    rw [matchingNum_pathGraph, edgeSet_subgraphOfAdj, encard_singleton] at hcard
    exact absurd hcard.2 (by decide)

end TauCeti.Examples.MatchingNumber
