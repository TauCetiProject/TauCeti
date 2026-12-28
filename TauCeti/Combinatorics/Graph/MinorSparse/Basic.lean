/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Minor-sparse multigraphs

A finite family of pairwise disjoint connected vertex sets of a multigraph has a quotient graph,
the simple graph in which two members are adjacent when an edge joins them. A multigraph is
`(c, k)`-minor-sparse when each of these quotients, on `s` members say, has at most `c (s + k)`
edges. The quotients are the simple graphs obtained by contracting the members and discarding
the other vertices, so the condition bounds the density of all minors, up to the additive
constant `k`. Loops and the multiplicity of parallel edges play no role.

## Main definitions

* `Graph.IsConnectedFamily`: a finite set of pairwise disjoint connected vertex sets.
* `Graph.quotientGraph`: the simple graph on the members of a family.
* `Graph.IsMinorSparse`: the bound `c (s + k)` on the number of edges of every quotient.

## Main results

* `Graph.IsMinorSparse.mono`: for `0 ≤ c` and `0 ≤ k'`, the constants `c` and `k` may be increased
  to `c'` and `k'`.
* `Graph.IsMinorSparse.anti`: subgraphs of a minor-sparse multigraph are minor-sparse.

## References

* openai/math, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, in
  `lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/`: `Map.Sparse` in
  `SeparatorSpec.lean` is an earlier formalization of minor-sparsity, in terms of labellings, for
  multigraphs of degree at most 4 and `c = 100`.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G H : Graph V E} {S : Finset (Set V)} {c c' k k' : ℝ}

/-- A connected family of a multigraph `G` is a finite set of pairwise disjoint sets of vertices of
`G`, each inducing a connected subgraph. Its members are nonempty, since a connected multigraph has
a vertex. -/
structure IsConnectedFamily (G : Graph V E) (S : Finset (Set V)) : Prop where
  /-- Distinct members are disjoint. -/
  pairwiseDisjoint : (S : Set (Set V)).PairwiseDisjoint id
  /-- Every member consists of vertices of the multigraph. -/
  subset_vertexSet : ∀ A ∈ S, A ⊆ V(G)
  /-- Every member induces a connected subgraph. -/
  connected : ∀ A ∈ S, (G.induce A).Connected

/-- The members of a connected family are nonempty. -/
theorem IsConnectedFamily.nonempty (hS : G.IsConnectedFamily S) {A : Set V} (hA : A ∈ S) :
    A.Nonempty :=
  (hS.connected A hA).nonempty

/-- The quotient graph of a family `S` of vertex sets of `G`: the simple graph on `S` in which two
distinct members are adjacent when some edge of `G` has one end in each. -/
def quotientGraph (G : Graph V E) (S : Finset (Set V)) : SimpleGraph S :=
  SimpleGraph.fromRel fun A B ↦ ∃ x ∈ (A : Set V), ∃ y ∈ (B : Set V), G.Adj x y

@[simp]
theorem quotientGraph_adj {A B : S} : (G.quotientGraph S).Adj A B ↔
    A ≠ B ∧ ∃ x ∈ (A : Set V), ∃ y ∈ (B : Set V), G.Adj x y := by
  simp only [quotientGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ or_iff_left_of_imp ?_
  rintro ⟨x, hx, y, hy, hxy⟩
  exact ⟨y, hy, x, hx, hxy.symm⟩

/-- The quotient graph of a family in a subgraph is a subgraph of its quotient graph in the whole
multigraph. -/
theorem quotientGraph_mono (hHG : H ≤ G) (S : Finset (Set V)) :
    H.quotientGraph S ≤ G.quotientGraph S := fun A B hAB ↦ by
  obtain ⟨hne, x, hx, y, hy, e, he⟩ := quotientGraph_adj.mp hAB
  exact quotientGraph_adj.mpr ⟨hne, x, hx, y, hy, e, hHG.isLink_mono he⟩

/-- A multigraph is `(c, k)`-minor-sparse when the quotient graph of every connected family `S` has
at most `c (|S| + k)` edges. -/
def IsMinorSparse (G : Graph V E) (c k : ℝ) : Prop :=
  ∀ S : Finset (Set V), G.IsConnectedFamily S →
    ((G.quotientGraph S).edgeSet.ncard : ℝ) ≤ c * (S.card + k)

theorem isMinorSparse_iff : G.IsMinorSparse c k ↔ ∀ S : Finset (Set V), G.IsConnectedFamily S →
    ((G.quotientGraph S).edgeSet.ncard : ℝ) ≤ c * (S.card + k) := Iff.rfl

/-- The constants of a minor-sparse multigraph have a nonnegative product, since the empty family is
connected. In particular `0 ≤ k` when `0 < c`. -/
theorem IsMinorSparse.mul_nonneg (hG : G.IsMinorSparse c k) : 0 ≤ c * k := by
  have hS : G.quotientGraph ∅ = ⊥ := Subsingleton.elim _ _
  simpa [hS] using hG ∅ ⟨by simp, by simp, by simp⟩

/-- For `0 ≤ c` and `0 ≤ k'`, increasing the constants `c` and `k` to `c'` and `k'` preserves
minor-sparsity. -/
theorem IsMinorSparse.mono (hG : G.IsMinorSparse c k) (hc : 0 ≤ c) (hcc' : c ≤ c')
    (hk' : 0 ≤ k') (hkk' : k ≤ k') : G.IsMinorSparse c' k' := fun S hS ↦
  calc ((G.quotientGraph S).edgeSet.ncard : ℝ) ≤ c * (S.card + k) := hG S hS
    _ ≤ c * (S.card + k') := by gcongr
    _ ≤ c' * (S.card + k') := by have := add_nonneg S.card.cast_nonneg hk'; gcongr

/-- A connected family of a subgraph is a connected family of the whole multigraph. -/
theorem IsConnectedFamily.mono (hHG : H ≤ G) (hS : H.IsConnectedFamily S) :
    G.IsConnectedFamily S where
  pairwiseDisjoint := hS.pairwiseDisjoint
  subset_vertexSet A hA := (hS.subset_vertexSet A hA).trans hHG.vertexSet_mono
  connected A hA := by
    have h := connected_iff_forall_reachable.mp (hS.connected A hA)
    refine connected_iff_forall_reachable.mpr ⟨h.1, fun x y hx hy ↦ (h.2 hx hy).mono ?_⟩
    exact ⟨subset_rfl, fun e x y hxy ↦ ⟨hHG.isLink_mono hxy.1, hxy.2⟩⟩

/-- A subgraph of a `(c, k)`-minor-sparse multigraph is `(c, k)`-minor-sparse. -/
theorem IsMinorSparse.anti (hHG : H ≤ G) (hG : G.IsMinorSparse c k) : H.IsMinorSparse c k := by
  refine fun S hS ↦ le_trans ?_ (hG S (hS.mono hHG))
  exact mod_cast ncard_le_ncard (SimpleGraph.edgeSet_mono (quotientGraph_mono hHG S)) (toFinite _)

end Graph
