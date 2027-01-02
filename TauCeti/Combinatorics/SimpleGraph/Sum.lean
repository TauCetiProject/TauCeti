/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Data.Fin.VecNotation
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Subgraph
import TauCeti.Data.Sym.Sym2

/-!
# Disjoint sums of graphs

Gaps in Mathlib's `SimpleGraph.sum` API, and the decidability of adjacency in Mathlib's complete
bipartite graph, the other graph on `V ⊕ W`.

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
are the pairs of subgraphs of `G` and `H`, and `SimpleGraph.encard_edgeSet_subgraphSumEquiv_symm`
that the edge counts of such a pair add up.

The supremum of graphs mapped by `Function.Embedding.sigmaMk` gives an indexed disjoint
union. Its adjacency is the original adjacency within each fiber, and there are no edges
between different fibers. This form supports decompositions such as deletion of a path-tree root.

Joining the two summands by an edge `s(inl v, inr w)` gives the graph
`(G ⊕g H) ⊔ edge (inl v) (inr w)`, which Mathlib shows is connected when `G` and `H` are. An
isomorphism of such joined graphs that matches the ends of the joining edges restricts, for
connected summands, to isomorphisms of the summands matching those ends.

Adjacency in Mathlib's complete bipartite graph `completeBipartiteGraph V W` is decidable by
`SimpleGraph.instDecidableRelCompleteBipartiteGraphAdj`, so its degrees and adjacency matrix are
defined without further instances, and `SimpleGraph.Iso.completeBipartiteGraphComm` exchanges its
two sides. The supremum of the two graphs is the join of `G` and `H`.

## Main results

* `TauCeti.instDecidableRelSumAdj` — adjacency in a disjoint sum is decidable;
* `SimpleGraph.instDecidableRelCompleteBipartiteGraphAdj` — adjacency in a complete bipartite graph
  is decidable;
* `SimpleGraph.Iso.completeBipartiteGraphComm` — exchanging the sides of a complete bipartite
  graph is an isomorphism;
* `SimpleGraph.sum_le_iff` — a graph contains a disjoint sum exactly when its two sides contain the
  summands;
* `TauCeti.sum_bot_bot` — a disjoint sum of edgeless graphs is edgeless;
* `SimpleGraph.coe_edgeSetSumEquiv_symm_inl`, `SimpleGraph.coe_edgeSetSumEquiv_symm_inr` — the
  edges of the two summands sit in the disjoint sum through the two inclusions;
* `SimpleGraph.subgraphSumEquiv`, `SimpleGraph.encard_edgeSet_subgraphSumEquiv_symm`,
  `SimpleGraph.ncard_edgeSet_subgraphSumEquiv_symm` — subgraphs of `G ⊕g H` are pairs of subgraphs
  of `G` and `H`, and their edge counts add, in `ℕ∞` and, for finitely many edges, in `ℕ`.
* `SimpleGraph.degree_sum_inl`, `SimpleGraph.degree_sum_inr` — the degree of a vertex of a
  disjoint sum is its degree in its summand.
* `SimpleGraph.Iso.sumInduceCompl`, `SimpleGraph.Iso.sumEmpty`,
  `SimpleGraph.nonempty_iso_top_sum_induce_of_adj` — a graph splits as a disjoint sum along a
  vertex set with no edges leaving it, an empty summand can be dropped, and an edge whose ends
  have no other neighbours splits off as a copy of `K₂`.
* `SimpleGraph.Preconnected.nonempty_iso_top_fin_two_of_adj` — a preconnected graph with an edge
  whose ends have no other neighbours is `K₂`.
* `SimpleGraph.Iso.sumSupEdgeCongr`, `SimpleGraph.Iso.sumSupEdgeComm` — isomorphisms of the
  summands matching the ends of the joining edges give an isomorphism of the graphs
  `(G ⊕g H) ⊔ edge (inl v) (inr w)` obtained by joining the summands by an edge, and the two
  summands of such a graph may be exchanged.
* `SimpleGraph.Iso.exists_iso_left_of_sumSupEdge`, `SimpleGraph.Iso.exists_iso_right_of_sumSupEdge`
  — connected graphs joined by an edge are determined, up to isomorphism, by the joined graph and
  the joining edge.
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

/-- Adjacency in the complete bipartite graph `completeBipartiteGraph V W` is decidable: two
vertices are adjacent when one lies in `V` and the other in `W`. -/
instance _root_.SimpleGraph.instDecidableRelCompleteBipartiteGraphAdj :
    DecidableRel (completeBipartiteGraph V W).Adj := fun v w ↦
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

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

/-- The complete bipartite graph is symmetric in its two sides up to isomorphism: exchanging the
sides is an isomorphism `completeBipartiteGraph V W ≃g completeBipartiteGraph W V`. -/
@[expose, simps!]
def Iso.completeBipartiteGraphComm :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp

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

/-- The number of edges, in `ℕ∞`, of the subgraph of `G ⊕g H` assembled from subgraphs `A` of `G`
and `B` of `H` is the sum of their numbers of edges. -/
theorem encard_edgeSet_subgraphSumEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W}
    (A : G.Subgraph) (B : H.Subgraph) :
    ((G.subgraphSumEquiv H).symm (A, B)).edgeSet.encard = A.edgeSet.encard + B.edgeSet.encard := by
  rw [subgraphSumEquiv_symm_apply, Subgraph.edgeSet_sup, Set.encard_union_eq,
    Subgraph.encard_edgeSet_map _ _ Sum.inl_injective.injOn,
    Subgraph.encard_edgeSet_map _ _ Sum.inr_injective.injOn]
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
  exact (Sym2.disjoint_range_map Set.isCompl_range_inl_range_inr.disjoint).mono
    (Set.image_subset_range _ _) (Set.image_subset_range _ _)

/-- The number of edges of the subgraph of `G ⊕g H` assembled from subgraphs `A` of `G` and `B` of
`H` with finitely many edges is the sum of their numbers of edges. -/
theorem ncard_edgeSet_subgraphSumEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W}
    {A : G.Subgraph} {B : H.Subgraph} (hA : A.edgeSet.Finite) (hB : B.edgeSet.Finite) :
    ((G.subgraphSumEquiv H).symm (A, B)).edgeSet.ncard = A.edgeSet.ncard + B.edgeSet.ncard := by
  rw [Set.ncard_def, encard_edgeSet_subgraphSumEquiv_symm,
    ENat.toNat_add hA.encard_lt_top.ne hB.encard_lt_top.ne, ← Set.ncard_def, ← Set.ncard_def]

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

/-- Vertices connected by a walk in an indexed disjoint union lie in the same fiber. -/
theorem fst_eq_of_reachable_iSup_map_sigmaMk {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) {p q : Σ i, V i}
    (h : (⨆ i, (G i).map (Function.Embedding.sigmaMk i)).Reachable p q) : p.1 = q.1 :=
  h.apply_eq_apply (f := Sigma.fst) fun _ _ hpq ↦
    by_contra fun hne ↦ not_adj_iSup_map_sigmaMk_of_fst_ne G hne hpq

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

/-- The disjoint sum of two graphs regular of the same degree is regular of that degree. -/
theorem IsRegularOfDegree.sum {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    [G.LocallyFinite] [H.LocallyFinite] [(G ⊕g H).LocallyFinite]
    (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree d) :
    (G ⊕g H).IsRegularOfDegree d := by
  rintro (v | w)
  · exact (degree_sum_inl v).trans (hG v)
  · exact (degree_sum_inr w).trans (hH w)

/-- A graph with no edge between `s` and `sᶜ` is the disjoint union of the subgraphs induced on
`s` and on `sᶜ`. -/
def Iso.sumInduceCompl (G : SimpleGraph V) (s : Set V) [DecidablePred (· ∈ s)]
    (h : ∀ x ∈ s, ∀ y ∉ s, ¬ G.Adj x y) : G.induce s ⊕g G.induce sᶜ ≃g G :=
  ⟨Equiv.Set.sumCompl s, by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
    · simp
    · simpa using h x hx y hy
    · simpa using fun hxy ↦ h y hy x hx hxy.symm
    · simp⟩

@[simp]
theorem Iso.sumInduceCompl_apply (G : SimpleGraph V) (s : Set V) [DecidablePred (· ∈ s)]
    (h : ∀ x ∈ s, ∀ y ∉ s, ¬ G.Adj x y) (x : s ⊕ (sᶜ : Set V)) :
    Iso.sumInduceCompl G s h x = Equiv.Set.sumCompl s x :=
  by
  rfl

@[simp]
theorem Iso.sumInduceCompl_symm_apply (G : SimpleGraph V) (s : Set V) [DecidablePred (· ∈ s)]
    (h : ∀ x ∈ s, ∀ y ∉ s, ¬ G.Adj x y) (x : V) :
    (Iso.sumInduceCompl G s h).symm x = (Equiv.Set.sumCompl s).symm x :=
  by
  rfl

/-- A disjoint union with a graph on an empty vertex type is isomorphic to the first graph. -/
def Iso.sumEmpty [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) : G ⊕g H ≃g G :=
  ⟨Equiv.sumEmpty V W, by
    rintro (a | a) (b | b)
    · simp
    all_goals exact isEmptyElim ‹W›⟩

@[simp]
theorem Iso.sumEmpty_apply [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) (x : V ⊕ W) :
    Iso.sumEmpty G H x = Equiv.sumEmpty V W x :=
  by
  rfl

@[simp]
theorem Iso.sumEmpty_symm_apply [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) (x : V) :
    (Iso.sumEmpty G H).symm x = (Equiv.sumEmpty V W).symm x :=
  by
  rfl

/-- If `a` and `b` are adjacent and have no other neighbours, then `G` is the disjoint union of
the edge `⊤` on `Fin 2` and the subgraph induced on the other vertices. -/
theorem nonempty_iso_top_sum_induce_of_adj {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    (ha : ∀ x, G.Adj a x → x = b) (hb : ∀ x, G.Adj b x → x = a) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g G.induce ({a, b}ᶜ : Set V)) := by
  classical
  let e := Iso.sumInduceCompl G {a, b} (by
    rintro x (rfl | rfl) y hy hxy
    · exact hy (.inr (ha y hxy))
    · exact hy (.inl (hb y hxy)))
  have hne := hab.ne
  let f : Fin 2 → ({a, b} : Set V) := ![⟨a, .inl rfl⟩, ⟨b, .inr rfl⟩]
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [f, Subtype.ext_iff]
    · rintro ⟨x, rfl | rfl⟩
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  let g : (⊤ : SimpleGraph (Fin 2)) ≃g G.induce ({a, b} : Set V) :=
    ⟨Equiv.ofBijective f hf, by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f, hab, hab.symm]⟩
  exact ⟨e.symm.trans (g.symm.sumCongr .refl)⟩

/-- A preconnected graph with two adjacent vertices that have no other neighbours is `K₂`: it is
the disjoint union of `K₂` and the graph on the other vertices, and that union is preconnected
only when there are no other vertices. -/
theorem Preconnected.nonempty_iso_top_fin_two_of_adj {G : SimpleGraph V} (hG : G.Preconnected)
    {a b : V} (hab : G.Adj a b) (ha : ∀ x, G.Adj a x → x = b) (hb : ∀ x, G.Adj b x → x = a) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨e⟩ := nonempty_iso_top_sum_induce_of_adj hab ha hb
  have : IsEmpty ({a, b}ᶜ : Set V) :=
    not_nonempty_iff.1 fun _ ↦ not_preconnected_sum ((Iso.preconnected_iff e).1 hG)
  exact ⟨e.trans (Iso.sumEmpty _ _)⟩

/-! ### Joining two graphs by an edge -/

section SumSupEdge

variable {G : SimpleGraph V} {H : SimpleGraph W} {V' W' : Type*} {G' : SimpleGraph V'}
  {H' : SimpleGraph W'}

/-- Isomorphisms of the summands that match the ends of the joining edges give an isomorphism of
the graphs obtained by joining the summands by an edge. -/
def Iso.sumSupEdgeCongr (φ : G ≃g G') (ψ : H ≃g H') {v : V} {w : W} {v' : V'} {w' : W'}
    (hv : φ v = v') (hw : ψ w = w') :
    (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (G' ⊕g H') ⊔ edge (.inl v') (.inr w') where
  toEquiv := Equiv.sumCongr φ.toEquiv ψ.toEquiv
  map_rel_iff' {a b} := by
    subst hv hw
    rcases a with a | a <;> rcases b with b | b <;> simp [edge_adj, Iso.map_adj_iff]

/-- The isomorphism induced by isomorphisms of the summands acts on the left summand by the first
isomorphism. -/
@[simp]
theorem Iso.sumSupEdgeCongr_inl (φ : G ≃g G') (ψ : H ≃g H') {v : V} {w : W} {v' : V'}
    {w' : W'} (hv : φ v = v') (hw : ψ w = w') (x : V) :
    Iso.sumSupEdgeCongr φ ψ hv hw (.inl x) = .inl (φ x) :=
  (rfl)

/-- The isomorphism induced by isomorphisms of the summands acts on the right summand by the second
isomorphism. -/
@[simp]
theorem Iso.sumSupEdgeCongr_inr (φ : G ≃g G') (ψ : H ≃g H') {v : V} {w : W} {v' : V'}
    {w' : W'} (hv : φ v = v') (hw : ψ w = w') (y : W) :
    Iso.sumSupEdgeCongr φ ψ hv hw (.inr y) = .inr (ψ y) :=
  (rfl)

/-- The two summands of a graph obtained by joining them by an edge may be exchanged. -/
def Iso.sumSupEdgeComm (v : V) (w : W) :
    (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (H ⊕g G) ⊔ edge (.inl w) (.inr v) where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {a b} := by
    rcases a with a | a <;> rcases b with b | b <;> simp [edge_adj, and_comm]

/-- Exchanging the summands sends the left summand to the right one. -/
@[simp]
theorem Iso.sumSupEdgeComm_inl (v : V) (w : W) (x : V) :
    Iso.sumSupEdgeComm (G := G) (H := H) v w (.inl x) = .inr x :=
  (rfl)

/-- Exchanging the summands sends the right summand to the left one. -/
@[simp]
theorem Iso.sumSupEdgeComm_inr (v : V) (w : W) (y : W) :
    Iso.sumSupEdgeComm (G := G) (H := H) v w (.inr y) = .inl y :=
  (rfl)

/-- Exchanging the summands back is the inverse of exchanging them. -/
@[simp]
theorem Iso.sumSupEdgeComm_symm (v : V) (w : W) :
    (Iso.sumSupEdgeComm (G := G) (H := H) v w).symm = Iso.sumSupEdgeComm w v := by
  ext x
  rcases x with x | x <;> rfl

/-- Vertices reachable from a left vertex of a disjoint sum are left vertices. -/
theorem exists_eq_inl_of_reachable_sum {a : V} {z : V ⊕ W}
    (h : (G ⊕g H).Reachable (.inl a) z) : ∃ x, z = .inl x := by
  rcases z with x | y
  · exact ⟨x, rfl⟩
  · exact (not_reachable_sum_inl_inr a y h).elim

/-- Vertices reachable from a right vertex of a disjoint sum are right vertices. -/
theorem exists_eq_inr_of_reachable_sum {b : W} {z : V ⊕ W}
    (h : (G ⊕g H).Reachable (.inr b) z) : ∃ y, z = .inr y := by
  rcases z with x | y
  · exact (not_reachable_sum_inl_inr x b h.symm).elim
  · exact ⟨y, rfl⟩

/-- The edges of the disjoint sum are the edges of the graph obtained by joining the summands by an
edge, other than the joining edge. -/
theorem sum_adj_iff_sup_edge_adj {v : V} {w : W} {x y : V ⊕ W} :
    (G ⊕g H).Adj x y ↔
      ((G ⊕g H) ⊔ edge (.inl v) (.inr w)).Adj x y ∧ ¬(edge (.inl v) (.inr w)).Adj x y := by
  rcases x with x | x <;> rcases y with y | y <;> simp [edge_adj]

/-- An isomorphism between two graphs obtained by joining connected graphs by an edge, which
matches the ends of the joining edges, restricts to an isomorphism of the left summands that
matches their ends of the joining edges. -/
theorem Iso.exists_iso_left_of_sumSupEdge (hG : G.Preconnected) (hG' : G'.Preconnected)
    {v : V} {w : W} {v' : V'} {w' : W'}
    (φ : (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (G' ⊕g H') ⊔ edge (.inl v') (.inr w'))
    (hv : φ (.inl v) = .inl v') (hw : φ (.inr w) = .inr w') : ∃ ψ : G ≃g G', ψ v = v' := by
  -- The isomorphism matches the joining edges, so it is also an isomorphism of the sums.
  have hedge (a b : V ⊕ W) :
      (edge (.inl v') (.inr w')).Adj (φ a) (φ b) ↔ (edge (.inl v) (.inr w)).Adj a b := by
    simp only [edge_adj, ← hv, ← hw, φ.injective.eq_iff, ne_eq]
  let σ : G ⊕g H ≃g G' ⊕g H' :=
    ⟨φ.toEquiv, fun {a b} ↦ by
      rw [sum_adj_iff_sup_edge_adj, sum_adj_iff_sup_edge_adj]
      exact and_congr φ.map_rel_iff (not_congr (hedge a b))⟩
  have hσ (x : V ⊕ W) : σ x = φ x := rfl
  -- The isomorphism of the sums preserves the left summands, which are connected.
  have hf (x : V) : ∃ x', σ (.inl x) = .inl x' := by
    refine exists_eq_inl_of_reachable_sum (G := G') (H := H') (a := v') ?_
    rw [← hv, ← hσ, Iso.reachable_iff]
    exact (hG v x).map Embedding.sumInl.toHom
  have hg (x' : V') : ∃ x, σ.symm (.inl x') = .inl x := by
    refine exists_eq_inl_of_reachable_sum (G := G) (H := H) (a := v) ?_
    have hv' : σ.symm (.inl v') = .inl v := σ.symm_apply_eq.2 hv.symm
    rw [← hv', Iso.reachable_iff]
    exact (hG' v' x').map Embedding.sumInl.toHom
  choose f hf using hf
  choose g hg using hg
  have hgf (x : V) : g (f x) = x :=
    Sum.inl_injective ((hg (f x)).symm.trans (σ.symm_apply_eq.2 (hf x).symm))
  have hfg (x' : V') : f (g x') = x' :=
    Sum.inl_injective ((hf (g x')).symm.trans ((σ.symm_apply_eq.1 (hg x')).symm))
  refine ⟨⟨⟨f, g, hgf, hfg⟩, fun {a b} ↦ ?_⟩, Sum.inl_injective ((hf v).symm.trans hv)⟩
  rw [Equiv.coe_fn_mk, ← sum_adj_inl (H := H'), ← hf, ← hf, σ.map_rel_iff, sum_adj_inl]

/-- An isomorphism between two graphs obtained by joining connected graphs by an edge, which
matches the ends of the joining edges, restricts to an isomorphism of the right summands that
matches their ends of the joining edges. -/
theorem Iso.exists_iso_right_of_sumSupEdge (hH : H.Preconnected) (hH' : H'.Preconnected)
    {v : V} {w : W} {v' : V'} {w' : W'}
    (φ : (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (G' ⊕g H') ⊔ edge (.inl v') (.inr w'))
    (hv : φ (.inl v) = .inl v') (hw : φ (.inr w) = .inr w') : ∃ χ : H ≃g H', χ w = w' :=
  Iso.exists_iso_left_of_sumSupEdge hH hH'
    (((Iso.sumSupEdgeComm v w).symm.trans φ).trans (Iso.sumSupEdgeComm v' w'))
    (by simp [hw]) (by simp [hv])

end SumSupEdge

end SimpleGraph
