/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Tree

/-!
# Equivalent reorderings of an elimination

Renumbering the vertices of a graph `G` on `Fin n` usually changes the fill created by elimination.
It does not when the new numbering `σ` is a *topological ordering* of the elimination tree, that is
when every vertex is still numbered before its parent, for instance a postordering of the tree.
Then the filled graph of the renumbered graph is the renumbered filled graph, and the elimination
trees correspond. In matrix terms, the reordered sparse symmetric matrix has the same fill.

A numbering is topological exactly when it keeps the order of the endpoints of every edge of the
filled graph, by Liu's theorem. The results are stated for an injective relabelling
`σ : Fin n ↪ Fin m`, so the new graph may have further, isolated, vertices.

Some condition on `σ` is needed: the path `0 – 1 – 2` has no fill, and exchanging `0` and `1` turns
it into the star with centre `0`, whose filled graph has the extra edge `{1, 2}`.

## Main results

* `SimpleGraph.forall_isEtreeParent_lt_iff`: a labelling increases from every vertex to its parent
  exactly when it increases along every edge of the filled graph.
* `SimpleGraph.filledGraph_map_of_forall_lt`: if `σ` increases along every edge of the filled
  graph, then the filled graph of the relabelled graph is the relabelled filled graph.
* `SimpleGraph.filledGraph_map_of_isTopological`: **equivalent reorderings**, a topological
  relabelling keeps the filled graph and the elimination tree up to the relabelling.

## References

* T. A. Davis, S. Rajamanickam and W. M. Sid-Lakhdar, *A survey of direct methods for sparse
  linear systems*, Acta Numerica 25 (2016), 383–566, Section 4.1, p. 398.
* J. W. H. Liu, *The role of elimination trees in sparse factorization*, SIAM J. Matrix Anal.
  Appl. 11 (1990), 134–172.
-/

public section

namespace SimpleGraph

variable {m n : ℕ}

/-- A labelling `f` of the vertices increases from every vertex to its parent in the elimination
tree exactly when it increases along every edge of the filled graph, from the smaller endpoint to
the larger. -/
theorem forall_isEtreeParent_lt_iff {G : SimpleGraph (Fin n)} {α : Type*} [Preorder α]
    {f : Fin n → α} :
    (∀ i j, G.IsEtreeParent j i → f j < f i) ↔
      ∀ i k, i < k → G.filledGraph.Adj i k → f i < f k := by
  refine ⟨fun h i k hik hadj ↦ ?_, fun h i j hp ↦ h j i hp.lt hp.adj⟩
  have := (transGen_isEtreeParent_of_adj G hik hadj).lift (p := (· < ·)) f fun a b ↦ h b a
  rwa [Relation.transGen_eq_self] at this

/-- A labelling that increases along every edge of the filled graph keeps the order of the endpoints
of every edge. -/
private theorem lt_iff_lt_of_filledGraph_adj {G : SimpleGraph (Fin n)} {α : Type*} [Preorder α]
    {f : Fin n → α} (hf : ∀ i k, i < k → G.filledGraph.Adj i k → f i < f k) {i k : Fin n}
    (h : G.filledGraph.Adj i k) : f i < f k ↔ i < k :=
  ⟨fun hik ↦ h.ne.lt_or_gt.resolve_right fun hki ↦ (hf k i hki h.symm).asymm hik,
    fun hik ↦ hf i k hik h⟩

/-- If an injective relabelling `σ` increases along every edge of the filled graph of `G`, from the
smaller endpoint to the larger, then the filled graph of the relabelled graph is the relabelled
filled graph. -/
theorem filledGraph_map_of_forall_lt (G : SimpleGraph (Fin n)) (σ : Fin n ↪ Fin m)
    (hσ : ∀ i k, i < k → G.filledGraph.Adj i k → σ i < σ k) :
    (G.map σ).filledGraph = G.filledGraph.map σ := by
  apply le_antisymm
  · -- The natural order is a perfect elimination ordering of the relabelled filled graph.
    refine filledGraph_le_of_isPerfectEliminationOrder (map_monotone σ G.le_filledGraph)
      (isPerfectEliminationOrder_iff.2 fun v x y hx hy hvx hvy hxy ↦ ?_)
    rw [map_adj] at hx hy
    obtain ⟨v, x, hx, rfl, rfl⟩ := hx
    obtain ⟨v', y, hy, hv, rfl⟩ := hy
    obtain rfl := σ.injective hv
    exact map_adj_apply.2 (filledGraph_adj_of_adj_of_adj hx hy
      ((lt_iff_lt_of_filledGraph_adj hσ hx).1 hvx) ((lt_iff_lt_of_filledGraph_adj hσ hy).1 hvy)
      (ne_of_apply_ne σ hxy))
  · -- The natural order is a perfect elimination ordering of the common part of the filled graph
    -- and of the pullback of the new filled graph: on its edges `σ` keeps the order.
    rw [map_le_iff_le_comap]
    refine (filledGraph_le_of_isPerfectEliminationOrder
      (H := G.filledGraph ⊓ (G.map σ).filledGraph.comap σ)
      (le_inf G.le_filledGraph (map_le_iff_le_comap.1 (le_filledGraph _)))
      (isPerfectEliminationOrder_iff.2 fun v x y hx hy hvx hvy hxy ↦ ?_)).trans inf_le_right
    rw [inf_adj, comap_adj] at hx hy ⊢
    exact ⟨filledGraph_adj_of_adj_of_adj hx.1 hy.1 hvx hvy hxy,
      filledGraph_adj_of_adj_of_adj hx.2 hy.2 (hσ v x hvx hx.1) (hσ v y hvy hy.1)
        (σ.injective.ne hxy)⟩

/-- **Equivalent reorderings.** If an injective relabelling `σ` numbers every vertex of the
elimination tree of `G` before its parent, as a postordering does, then the filled graph of the
relabelled graph is the relabelled filled graph, and `i` is the parent of `j` for `G` exactly when
`σ i` is the parent of `σ j` for the relabelled graph. -/
theorem filledGraph_map_of_isTopological (G : SimpleGraph (Fin n)) (σ : Fin n ↪ Fin m)
    (hσ : ∀ i j, G.IsEtreeParent j i → σ j < σ i) :
    (G.map σ).filledGraph = G.filledGraph.map σ ∧
      ∀ i j, (G.map σ).IsEtreeParent (σ j) (σ i) ↔ G.IsEtreeParent j i := by
  have hedge := forall_isEtreeParent_lt_iff.1 hσ
  have hmap := filledGraph_map_of_forall_lt G σ hedge
  refine ⟨hmap, fun i j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hadj : G.filledGraph.Adj j i := by simpa only [hmap, map_adj_apply] using h.adj
    have hji : j < i := (lt_iff_lt_of_filledGraph_adj hedge hadj).1 h.lt
    -- The parent `p` of `j` satisfies `p ≤ i` in the old and `i ≤ p` in the new numbering.
    obtain ⟨p, hp, hpi⟩ := exists_isEtreeParent_le_of_adj hji hadj
    have hip : σ i ≤ σ p :=
      h.le_of_adj (hσ p j hp) (by simpa only [hmap, map_adj_apply] using hp.adj)
    obtain rfl | hpi := hpi.eq_or_lt
    · exact hp
    · exact absurd hip (hedge p i hpi
        (filledGraph_adj_of_adj_of_adj hp.adj hadj hp.lt hji hpi.ne)).not_ge
  · have hadj : (G.map σ).filledGraph.Adj (σ j) (σ i) := by
      simpa only [hmap, map_adj_apply] using h.adj
    refine isEtreeParent_iff.2 ⟨hσ i j h, hadj, fun k hjk hk ↦ ?_⟩
    rw [hmap, map_adj] at hk
    obtain ⟨j', k, hk, hj, rfl⟩ := hk
    obtain rfl := σ.injective hj
    replace hjk : j' < k := (lt_iff_lt_of_filledGraph_adj hedge hk).1 hjk
    obtain rfl | hik := (h.le_of_adj hjk hk).eq_or_lt
    · exact le_rfl
    · exact (hedge i k hik (filledGraph_adj_of_adj_of_adj h.adj hk h.lt hjk hik.ne)).le

end SimpleGraph
