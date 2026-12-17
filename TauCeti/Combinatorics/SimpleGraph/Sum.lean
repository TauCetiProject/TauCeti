/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import TauCeti.Combinatorics.SimpleGraph.Subgraph

/-!
# Disjoint sums of graphs

Five gaps in Mathlib's `SimpleGraph.sum` API.

`SimpleGraph.sum` has no `DecidableRel` instance in Mathlib. Consequently, even when adjacency in
both summands is decidable, `(G ⊕g H).edgeFinset` is not expressible without supplying an
instance. `TauCeti.instDecidableRelSumAdj` supplies it by the four-way case split in the definition
of `SimpleGraph.sum`.

Nor does it describe the graphs containing a disjoint sum: `SimpleGraph.sum_le_iff` says a graph on
`V ⊕ W` contains `G ⊕g H` exactly when its two sides contain `G` and `H`, which is how containing a
disjoint union of patterns splits into two independent containment events.

`SimpleGraph.sum` has no `bot` law in Mathlib either: `TauCeti.sum_bot_bot` says a disjoint sum
of edgeless graphs is edgeless, the form in which a graph parameter that is multiplicative over
disjoint sums is evaluated on an edgeless graph.

Finally, Mathlib's `SimpleGraph.edgeSetSumEquiv`, implemented by `Sym2.fromRelNdrec`, comes with
no evaluation lemmas. `SimpleGraph.coe_edgeSetSumEquiv_symm_inl` and
`SimpleGraph.coe_edgeSetSumEquiv_symm_inr` say that its inverse sends an edge of either summand to
its image under the corresponding inclusion, which is how a product over the edges of `G ⊕g H`
splits into products over the edges of `G` and of `H`.

Nor does Mathlib describe the subgraphs of a disjoint sum: `SimpleGraph.subgraphSumEquiv` says they
are the pairs of subgraphs of `G` and `H`, and `SimpleGraph.ncard_edgeSet_subgraphSumEquiv_symm`
that the edge counts of such a pair add up.

The supremum of graphs mapped by `Function.Embedding.sigmaMk` gives an indexed disjoint
union. Its adjacency is the original adjacency within each fiber, and there are no edges
between different fibers. This form supports decompositions such as deletion of a path-tree root.

## Main results

* `TauCeti.instDecidableRelSumAdj` — adjacency in a disjoint sum is decidable;
* `SimpleGraph.sum_le_iff` — a graph contains a disjoint sum exactly when its two sides contain the
  summands;
* `TauCeti.sum_bot_bot` — a disjoint sum of edgeless graphs is edgeless;
* `SimpleGraph.coe_edgeSetSumEquiv_symm_inl`, `SimpleGraph.coe_edgeSetSumEquiv_symm_inr` — the
  edges of the two summands sit in the disjoint sum through the two inclusions;
* `SimpleGraph.subgraphSumEquiv`, `SimpleGraph.ncard_edgeSet_subgraphSumEquiv_symm` — subgraphs of
  `G ⊕g H` are pairs of subgraphs of `G` and `H`, and their edge counts add.
* `SimpleGraph.degree_sum_inl`, `SimpleGraph.degree_sum_inr` — the degree of a vertex of a
  disjoint sum is its degree in its summand.
* `SimpleGraph.Iso.induceSumCompl` — a graph with no edges between `s` and `sᶜ` is isomorphic to
  the disjoint sum of its restrictions to `s` and `sᶜ`;
  `SimpleGraph.Iso.induceSumCompl_symm_apply_of_mem` and
  `SimpleGraph.Iso.induceSumCompl_symm_apply_of_notMem` evaluate its inverse.
-/

public section

namespace TauCeti

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Adjacency in a disjoint sum of graphs is decidable: `SimpleGraph.sum` splits on which sides its
two arguments lie, and vertices on opposite sides are never adjacent. -/
instance instDecidableRelSumAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inr u, .inr v => ‹DecidableRel H.Adj› u v
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

/-- A graph on `V ⊕ W` contains the disjoint sum `G ⊕g H` exactly when its restrictions to the two
sides contain `G` and `H`: the sum has no edges across the sides. -/
@[simp]
theorem _root_.SimpleGraph.sum_le_iff {K : SimpleGraph (V ⊕ W)} :
    G ⊕g H ≤ K ↔ G ≤ K.comap Sum.inl ∧ H ≤ K.comap Sum.inr := by
  -- `G ⊕g H` is the join of the images of `G` and `H`; bound each through the map–comap Galois
  -- connection of the embeddings `Function.Embedding.inl/inr`, which coerce to `Sum.inl/inr`.
  rw [← map_inl_sup_map_inr, sup_le_iff]
  exact (map_le_iff_le_comap (f := .inl)).and (map_le_iff_le_comap (f := .inr))

/-- A disjoint sum of edgeless graphs is edgeless: no edge is contributed by either summand, and
none across the two sides. -/
@[simp]
theorem sum_bot_bot : ((⊥ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)) = ⊥ := by
  rw [eq_bot_iff, sum_le_iff]
  exact ⟨bot_le, bot_le⟩

-- Both evaluation lemmas reduce the `Sym2.fromRelNdrec` implementation of `edgeSetSumEquiv` on an
-- edge `s(a, b)`, which holds by `rfl` once the edge is split into its endpoints.

/-- The inverse of `SimpleGraph.edgeSetSumEquiv` sends an edge of `G` to its image under the left
inclusion `Sum.inl`. -/
@[simp]
theorem _root_.SimpleGraph.coe_edgeSetSumEquiv_symm_inl (e : G.edgeSet) :
    ((edgeSetSumEquiv.symm (.inl e) : (G ⊕g H).edgeSet) : Sym2 (V ⊕ W)) =
      Sym2.map Sum.inl (e : Sym2 V) := by
  obtain ⟨⟨a, b⟩, _⟩ := e
  rfl

/-- The inverse of `SimpleGraph.edgeSetSumEquiv` sends an edge of `H` to its image under the right
inclusion `Sum.inr`. -/
@[simp]
theorem _root_.SimpleGraph.coe_edgeSetSumEquiv_symm_inr (e : H.edgeSet) :
    ((edgeSetSumEquiv.symm (.inr e) : (G ⊕g H).edgeSet) : Sym2 (V ⊕ W)) =
      Sym2.map Sum.inr (e : Sym2 W) := by
  obtain ⟨⟨a, b⟩, _⟩ := e
  rfl

end TauCeti

namespace SimpleGraph

variable {V W : Type*}

/-- Subgraphs of the disjoint sum `G ⊕g H` correspond to pairs of subgraphs of `G` and `H`: a
subgraph is sent to its preimages along the two inclusions, and a pair to the union of its
images. -/
@[expose, simps]
def subgraphSumEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).Subgraph ≃ G.Subgraph × H.Subgraph where
  toFun M := (M.comap Embedding.sumInl.toHom, M.comap Embedding.sumInr.toHom)
  invFun A := A.1.map Embedding.sumInl.toHom ⊔ A.2.map Embedding.sumInr.toHom
  left_inv M := by
    ext x
    · cases x <;> simp
    · rename_i y
      have := @M.adj_sub x y
      cases x <;> cases y <;> simp_all [Relation.Map]
  right_inv A := by
    obtain ⟨A, B⟩ := A
    ext x
    · simp
    · simpa [Relation.Map] using @A.adj_sub x
    · simp
    · simpa [Relation.Map] using @B.adj_sub x

/-- The number of edges of the subgraph of `G ⊕g H` assembled from subgraphs `A` of `G` and `B` of
`H` with finitely many edges is the sum of their numbers of edges. -/
theorem ncard_edgeSet_subgraphSumEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W}
    {A : G.Subgraph} {B : H.Subgraph} (hA : A.edgeSet.Finite) (hB : B.edgeSet.Finite) :
    ((G.subgraphSumEquiv H).symm (A, B)).edgeSet.ncard = A.edgeSet.ncard + B.edgeSet.ncard := by
  have hA' : (A.map (Embedding.sumInl (H := H)).toHom).edgeSet.Finite := by
    rw [Subgraph.edgeSet_map]
    exact hA.image _
  have hB' : (B.map (Embedding.sumInr (G := G)).toHom).edgeSet.Finite := by
    rw [Subgraph.edgeSet_map]
    exact hB.image _
  rw [subgraphSumEquiv_symm_apply, Subgraph.edgeSet_sup, Set.ncard_union_eq ?_ hA' hB',
    Subgraph.ncard_edgeSet_map _ _ Sum.inl_injective.injOn,
    Subgraph.ncard_edgeSet_map _ _ Sum.inr_injective.injOn]
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map, Set.disjoint_left]
  rintro _ ⟨e, -, rfl⟩ ⟨f, -, h⟩
  induction e using Sym2.ind
  induction f using Sym2.ind
  simp at h

/-- Within one fiber, the supremum of graphs mapped into a sigma type has exactly the
adjacency of that fiber. -/
@[simp↓]
theorem iSup_map_sigmaMk_adj {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (i : ι) (u v : V i) :
    (⨆ j, (G j).map (Function.Embedding.sigmaMk j)).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v := by
  constructor
  · intro h
    obtain ⟨j, h⟩ := iSup_adj.1 h
    obtain ⟨u', v', huv, hu, hv⟩ := (map_adj _ _ _ _).1 h
    cases hu
    cases hv
    exact huv
  · intro h
    exact iSup_adj.2 ⟨i, (map_adj _ _ _ _).2 ⟨u, v, h, rfl, rfl⟩⟩

/-- The supremum of graphs mapped into separate sigma fibers has no edge between
vertices with different indices. -/
@[simp↓]
theorem not_adj_iSup_map_sigmaMk_of_fst_ne {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) {p q : Σ i, V i} (h : p.1 ≠ q.1) :
    ¬ (⨆ i, (G i).map (Function.Embedding.sigmaMk i)).Adj p q := by
  intro hpq
  obtain ⟨i, hi⟩ := iSup_adj.1 hpq
  obtain ⟨u, v, _, rfl, rfl⟩ := (map_adj _ _ _ _).1 hi
  exact h rfl

/-- The degree of a vertex of the left summand in a disjoint sum is its degree in the summand. -/
@[simp]
theorem degree_sum_inl {G : SimpleGraph V} {H : SimpleGraph W} (v : V)
    [Fintype (G.neighborSet v)] [Fintype ((G ⊕g H).neighborSet (.inl v))] :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  let : Fintype ((G ⊕g H).neighborSet (Embedding.sumInl (G := G) (H := H) v)) :=
    inferInstanceAs (Fintype ((G ⊕g H).neighborSet (.inl v)))
  refine Embedding.degree_eq_of_neighborSet_subset_range
    (f := Embedding.sumInl (G := G) (H := H)) (v := v) ?_
  rw [Embedding.sumInl_apply, neighborSet_sum_inl]
  exact Set.image_subset_range _ _

/-- The degree of a vertex of the right summand in a disjoint sum is its degree in the summand. -/
@[simp]
theorem degree_sum_inr {G : SimpleGraph V} {H : SimpleGraph W} (w : W)
    [Fintype (H.neighborSet w)] [Fintype ((G ⊕g H).neighborSet (.inr w))] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  let : Fintype ((G ⊕g H).neighborSet (Embedding.sumInr (G := G) (H := H) w)) :=
    inferInstanceAs (Fintype ((G ⊕g H).neighborSet (.inr w)))
  refine Embedding.degree_eq_of_neighborSet_subset_range
    (f := Embedding.sumInr (G := G) (H := H)) (v := w) ?_
  rw [Embedding.sumInr_apply, neighborSet_sum_inr]
  exact Set.image_subset_range _ _

/-- If no edge of `G` joins a set `s` of vertices to its complement, then `G` is isomorphic to the
disjoint sum of the subgraphs induced on `s` and on `sᶜ`. `Equiv.Set.sumCompl` as a graph
isomorphism. -/
def Iso.induceSumCompl {G : SimpleGraph V} (s : Set V) [DecidablePred (· ∈ s)]
    (h : ∀ a ∈ s, ∀ b ∉ s, ¬G.Adj a b) : G.induce s ⊕g G.induce sᶜ ≃g G where
  toEquiv := Equiv.Set.sumCompl s
  map_rel_iff' := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩)
    · simp
    · simpa using h a ha b hb
    · simpa using fun hab ↦ h b hb a ha hab.symm
    · simp

/-- The underlying equivalence of `SimpleGraph.Iso.induceSumCompl` is `Equiv.Set.sumCompl`. -/
@[simp]
theorem Iso.toEquiv_induceSumCompl {G : SimpleGraph V} (s : Set V) [DecidablePred (· ∈ s)]
    (h : ∀ a ∈ s, ∀ b ∉ s, ¬G.Adj a b) :
    (Iso.induceSumCompl s h).toEquiv = Equiv.Set.sumCompl s := (rfl)

/-- On the first summand, `SimpleGraph.Iso.induceSumCompl` is the inclusion of `s`. -/
@[simp]
theorem Iso.induceSumCompl_inl {G : SimpleGraph V} (s : Set V) [DecidablePred (· ∈ s)]
    (h : ∀ a ∈ s, ∀ b ∉ s, ¬G.Adj a b) (a : s) : Iso.induceSumCompl s h (.inl a) = a := (rfl)

/-- On the second summand, `SimpleGraph.Iso.induceSumCompl` is the inclusion of `sᶜ`. -/
@[simp]
theorem Iso.induceSumCompl_inr {G : SimpleGraph V} (s : Set V) [DecidablePred (· ∈ s)]
    (h : ∀ a ∈ s, ∀ b ∉ s, ¬G.Adj a b) (a : (sᶜ : Set V)) :
    Iso.induceSumCompl s h (.inr a) = a := (rfl)

/-- The inverse of `SimpleGraph.Iso.induceSumCompl` sends a vertex of `s` to the first summand. -/
@[simp]
theorem Iso.induceSumCompl_symm_apply_of_mem {G : SimpleGraph V} {s : Set V}
    [DecidablePred (· ∈ s)] (h : ∀ a ∈ s, ∀ b ∉ s, ¬G.Adj a b) {v : V} (hv : v ∈ s) :
    (Iso.induceSumCompl s h).symm v = .inl ⟨v, hv⟩ :=
  Equiv.Set.sumCompl_symm_apply_of_mem hv

/-- The inverse of `SimpleGraph.Iso.induceSumCompl` sends a vertex outside `s` to the second
summand. -/
@[simp]
theorem Iso.induceSumCompl_symm_apply_of_notMem {G : SimpleGraph V} {s : Set V}
    [DecidablePred (· ∈ s)] (h : ∀ a ∈ s, ∀ b ∉ s, ¬G.Adj a b) {v : V} (hv : v ∉ s) :
    (Iso.induceSumCompl s h).symm v = .inr ⟨v, hv⟩ :=
  Equiv.Set.sumCompl_symm_apply_of_notMem hv

end SimpleGraph
