/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Imprimitive strongly regular graphs

A strongly regular graph with parameters `(n, k, ℓ, μ)` is primitive when it and its complement
are connected; for a graph that is neither complete nor edgeless this means `0 < μ < k`. This file
describes the two boundary cases, which determine the graph up to isomorphism.

* If `μ = 0`, two vertices with a common neighbour are adjacent, so adjacency is transitive on
  distinct vertices: the graph is a disjoint union of complete graphs, each on `k + 1` vertices,
  that is `m K_(k + 1)` with `m = n / (k + 1)`.
* If `μ = k`, two distinct nonadjacent vertices have the same neighbours, so nonadjacency is
  transitive: the graph is complete multipartite, each part of `n - k` vertices, that is the
  complete equipartite graph `K_(m × (n - k))` with `m = n / (n - k)`.

Neither statement excludes complete or edgeless graphs. The complete graph `K_n` satisfies
Mathlib's `SimpleGraph.IsSRGWith n (n - 1) (n - 2) μ` for every `μ`: with `μ = 0` it is one
complete graph, and with `μ = n - 1 = k` it is complete multipartite with parts of one vertex.
Conversely, `m K_a` and `K_(m × a)` are strongly regular with `μ = 0` and `μ = k`
(`TauCeti.compl_completeEquipartiteGraph_isSRGWith`, `TauCeti.completeEquipartiteGraph_isSRGWith`).

## Main results

* `SimpleGraph.IsSRGWith.isCompleteMultipartite_compl`: for `μ = 0` the complement is complete
  multipartite, that is, the graph is a disjoint union of complete graphs.
* `SimpleGraph.IsSRGWith.nonempty_iso_compl_completeEquipartiteGraph`: for `μ = 0` the graph is
  isomorphic to `m K_(k + 1)`, the complement of `K_(m × (k + 1))`, with `m = n / (k + 1)`.
* `SimpleGraph.IsSRGWith.isCompleteMultipartite`: for `μ = k` the graph is complete multipartite.
* `SimpleGraph.IsSRGWith.nonempty_iso_completeEquipartiteGraph`: for `μ = k` the graph is
  isomorphic to `K_(m × (n - k))` with `m = n / (n - k)`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  §9.1.4, pp. 115–116 of the authors' version.
-/

public section

namespace SimpleGraph.IsSRGWith

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ : ℕ}

/-- A strongly regular graph with `μ = 0` is a disjoint union of complete graphs: its complement
is complete multipartite, since two vertices with a common neighbour are adjacent. -/
theorem isCompleteMultipartite_compl (h : G.IsSRGWith n k ℓ 0) : Gᶜ.IsCompleteMultipartite := by
  refine isCompleteMultipartite_compl_iff.2 fun u v w huv hvw huw ↦ ?_
  by_contra hnadj
  have hcard := h.of_not_adj huw hnadj
  rw [Fintype.card_eq_zero_iff] at hcard
  exact hcard.false ⟨v, G.mem_commonNeighbors.2 ⟨huv, hvw.symm⟩⟩

/-- A strongly regular graph with parameters `(n, k, ℓ, 0)` is isomorphic to the disjoint union
`m K_(k + 1)` of `m = n / (k + 1)` complete graphs on `k + 1` vertices. -/
theorem nonempty_iso_compl_completeEquipartiteGraph (h : G.IsSRGWith n k ℓ 0) :
    Nonempty (G ≃g (completeEquipartiteGraph (n / (k + 1)) (k + 1))ᶜ) := by
  rw [← h.card]
  exact h.regular.nonempty_iso_compl_completeEquipartiteGraph h.isCompleteMultipartite_compl

/-- A strongly regular graph with `μ = k` is complete multipartite: two distinct nonadjacent
vertices have the same neighbours, so nonadjacency is transitive. -/
theorem isCompleteMultipartite (h : G.IsSRGWith n k ℓ k) : G.IsCompleteMultipartite where
  trans u v w huv hvw huw := by
    rcases eq_or_ne u v with rfl | hne
    · exact hvw huw
    -- All `k` neighbours of `u` are among the `k` common neighbours of `u` and `v`.
    have hcard := h.of_not_adj hne huv
    rw [← h.regular u, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
    have heq := Set.eq_of_subset_of_ncard_le (G.commonNeighbors_subset_neighborSet_left u v)
      hcard.ge (Set.toFinite _)
    have hw : w ∈ G.commonNeighbors u v := heq ▸ huw
    exact hvw (G.mem_commonNeighbors.1 hw).2

/-- A strongly regular graph with parameters `(n, k, ℓ, k)` is isomorphic to the complete
equipartite graph `K_(m × (n - k))` with `m = n / (n - k)` parts of `n - k` vertices each. -/
theorem nonempty_iso_completeEquipartiteGraph (h : G.IsSRGWith n k ℓ k) :
    Nonempty (G ≃g completeEquipartiteGraph (n / (n - k)) (n - k)) := by
  rw [← h.card]
  exact h.regular.nonempty_iso_completeEquipartiteGraph h.isCompleteMultipartite

end SimpleGraph.IsSRGWith
