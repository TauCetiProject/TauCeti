/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.SimpleGraph
public import Mathlib.Basic.Real.Basic

/-!
# Vertex expansion of multidigraphs

A multidigraph `G` is a `(K, A)` vertex expander (`TauCeti.MultiDigraph.IsVertexExpander`) if
every set `S` of at most `K` vertices has at least `A * #S` distinct out-neighbours. Outgoing
neighbourhoods are used throughout; see `TauCeti.MultiDigraph.outNeighborFinset`.

For bipartite expansion, a finite set `L` of vertices is a left part of `G`
(`TauCeti.MultiDigraph.IsBipartiteWithLeft`) if no edge joins two vertices of `L` or two vertices
outside `L`. The multidigraph is in the class `Bip(n, r)` with left part `L`
(`TauCeti.MultiDigraph.IsBalancedLeftRegularBipartite`) if moreover `L` has `n` of the `2 * n`
vertices and every left vertex has out-degree `r`, and it is a `(K, A)` bipartite vertex expander
with left part `L` (`TauCeti.MultiDigraph.IsBipartiteVertexExpander`) if it lies in some
`Bip(n, r)` with that left part and every set of at most `K` left vertices has at least `A` times
as many out-neighbours.

## Main definitions

* `TauCeti.MultiDigraph.IsVertexExpander`: `(K, A)` vertex expansion.
* `TauCeti.MultiDigraph.IsBipartiteWithLeft`, `TauCeti.MultiDigraph.IsBalancedLeftRegularBipartite`,
  `TauCeti.MultiDigraph.IsBipartiteVertexExpander`: bipartite vertex expansion.

## Main results

* `TauCeti.MultiDigraph.isVertexExpander_iff`: every set of at most `K` vertices expands by `A`.
* `TauCeti.MultiDigraph.IsVertexExpander.mono`,
  `TauCeti.MultiDigraph.IsBipartiteVertexExpander.mono`: expansion persists when `K` and `A`
  decrease.
* `TauCeti.MultiDigraph.isBipartiteWithLeft_iff`: `L` is a left part exactly when every edge has
  exactly one endpoint in `L`.
* `SimpleGraph.isVertexExpander_top_toMultiDigraph`: the complete graph on `n` vertices is a
  `(1, n - 1)` vertex expander.
* `TauCeti.MultiDigraph.not_isVertexExpander_of_isEmpty`: a multidigraph without edges on a
  nonempty vertex type is not a `(K, A)` vertex expander when `1 ≤ K` and `0 < A`.

The file ends with an example: a single edge `0 → 1` on two vertices is a `(1, 1)` bipartite
vertex expander with left part `{0}`.

## References

* S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7
  (2012), Chapter 4, Definition 4.1 (vertex expansion, here with outgoing neighbourhoods).
* *Formalising Expander Graphs*, notes accompanying the Lean repository LeanExpanderGraph
  <https://github.com/sjh227/LeanExpanderGraph>, Definition 27 (bipartite vertex expansion); the
  expansion predicates follow that repository.
-/

public section

open Finset

namespace TauCeti

namespace MultiDigraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : MultiDigraph V E)

/-- A multidigraph is a `(K, A)` vertex expander if every set `S` of at most `K` vertices has at
least `A * #S` out-neighbours. -/
def IsVertexExpander (K A : ℝ) : Prop :=
  ∀ S : Finset V, A * #S ≤ #(G.outNeighborFinset S) ∨ K < #S

omit [Fintype E] [DecidableEq V] in
/-- A set `L` of vertices is a left part of a multidigraph if no edge joins two vertices of `L` or
two vertices outside `L`. -/
def IsBipartiteWithLeft (L : Finset V) : Prop :=
  (∀ e, G.src e ∈ L → G.tgt e ∉ L) ∧ ∀ e, G.src e ∉ L → G.tgt e ∈ L

/-- A multidigraph is in the class `Bip(n, r)` with left part `L` if `L` is a left part with `n` of
the `2 * n` vertices and every vertex of `L` has out-degree `r`. -/
def IsBalancedLeftRegularBipartite [Fintype V] (n r : ℕ) (L : Finset V) : Prop :=
  #L = n ∧ Fintype.card V = 2 * n ∧ G.IsBipartiteWithLeft L ∧ ∀ u ∈ L, G.outDegree u = r

/-- A multidigraph is a `(K, A)` bipartite vertex expander with left part `L` if it lies in some
`Bip(n, r)` with that left part and every set `S` of at most `K` vertices of `L` has at least
`A * #S` out-neighbours. -/
def IsBipartiteVertexExpander [Fintype V] (K A : ℝ) (L : Finset V) : Prop :=
  ∃ n r : ℕ, G.IsBalancedLeftRegularBipartite n r L ∧
    ∀ S ⊆ L, A * #S ≤ #(G.outNeighborFinset S) ∨ K < #S

variable {G}

/-- A `(K, A)` vertex expander: every set `S` of at most `K` vertices has at least `A * #S`
out-neighbours. -/
theorem isVertexExpander_iff {K A : ℝ} :
    G.IsVertexExpander K A ↔ ∀ S : Finset V, #S ≤ K → A * #S ≤ #(G.outNeighborFinset S) := by
  simp only [IsVertexExpander, or_iff_not_imp_right, not_lt]

/-- Vertex expansion persists when the size bound `K` and the expansion factor `A` decrease. -/
theorem IsVertexExpander.mono {K K' A A' : ℝ} (h : G.IsVertexExpander K A) (hK : K' ≤ K)
    (hA : A' ≤ A) : G.IsVertexExpander K' A' := fun S ↦
  (h S).imp (le_trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) hK.trans_lt

omit [Fintype E] [DecidableEq V] in
/-- `L` is a left part exactly when every edge has exactly one endpoint in `L`. -/
theorem isBipartiteWithLeft_iff {L : Finset V} :
    G.IsBipartiteWithLeft L ↔ ∀ e, (G.src e ∈ L ↔ G.tgt e ∉ L) := by
  simp only [IsBipartiteWithLeft, ← forall_and]
  exact forall_congr' fun e ↦ ⟨fun h ↦ ⟨h.1, fun ht ↦ by_contra fun hs ↦ ht (h.2 hs)⟩,
    fun h ↦ ⟨h.1, fun hs ↦ by_contra fun ht ↦ hs (h.2 ht)⟩⟩

/-- Bipartite vertex expansion persists when the size bound `K` and the expansion factor `A`
decrease. -/
theorem IsBipartiteVertexExpander.mono [Fintype V] {K K' A A' : ℝ} {L : Finset V}
    (h : G.IsBipartiteVertexExpander K A L) (hK : K' ≤ K) (hA : A' ≤ A) :
    G.IsBipartiteVertexExpander K' A' L := by
  obtain ⟨n, r, hb, hS⟩ := h
  exact ⟨n, r, hb, fun S hSL ↦ (hS S hSL).imp
    (le_trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) hK.trans_lt⟩

/-- A multidigraph without edges on a nonempty vertex type is not a `(K, A)` vertex expander when
`1 ≤ K` and `0 < A`: a single vertex has no out-neighbours. -/
theorem not_isVertexExpander_of_isEmpty [IsEmpty E] [Nonempty V] {K A : ℝ} (hK : 1 ≤ K)
    (hA : 0 < A) : ¬ G.IsVertexExpander K A := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : G.outNeighborFinset {v} = ∅ := by
    ext w
    simp
  rcases h {v} with h | h
  · exact not_le.2 hA (by simpa [hv] using h)
  · exact not_le.2 (by simpa using h : K < 1) hK

end MultiDigraph

end TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete graph on `n` vertices is a `(1, n - 1)` vertex expander: a single vertex has the
other `n - 1` vertices as out-neighbours. -/
theorem isVertexExpander_top_toMultiDigraph :
    (⊤ : SimpleGraph V).toMultiDigraph.IsVertexExpander 1 (Fintype.card V - 1) := by
  refine TauCeti.MultiDigraph.isVertexExpander_iff.2 fun S hS ↦ ?_
  obtain h | h : #S = 0 ∨ #S = 1 := by
    have : #S ≤ 1 := by exact_mod_cast hS
    omega
  · simp [Finset.card_eq_zero.1 h]
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    rw [outNeighborFinset_toMultiDigraph, Finset.singleton_biUnion, neighborFinset_top,
      Finset.card_compl, Finset.card_singleton, Nat.cast_sub hV]
    simp

end SimpleGraph

namespace TauCeti.MultiDigraph

/- A single edge from `0` to `1` on two vertices is a `(1, 1)` bipartite vertex expander with left
part `{0}`, in the class `Bip(1, 1)`. -/
example :
    (⟨fun _ ↦ 0, fun _ ↦ 1⟩ : MultiDigraph (Fin 2) Unit).IsBipartiteVertexExpander 1 1 {0} := by
  refine ⟨1, 1, ⟨rfl, rfl, ⟨by simp, by simp⟩, fun u hu ↦ ?_⟩, fun S hS ↦ Or.inl ?_⟩
  · rw [← card_outEdges, card_eq_one]
    exact ⟨(), by ext; simp [mem_singleton.1 hu]⟩
  · rcases subset_singleton_iff.1 hS with rfl | rfl
    · simp
    · have h1 : (⟨fun _ ↦ 0, fun _ ↦ 1⟩ : MultiDigraph (Fin 2) Unit).outNeighborFinset {0} =
          {1} := by
        ext w
        simp [eq_comm]
      simp [h1]

end TauCeti.MultiDigraph
