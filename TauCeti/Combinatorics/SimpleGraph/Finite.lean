/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sym.NatCard
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Data.Finset.Sym
import TauCeti.Data.Multiset.Fintype
import TauCeti.GroupTheory.Perm.Basic

/-!
# Finite simple graphs

A nonempty graph with finitely many edges has an edge minimizing any linearly ordered weight, and
an oriented edge maximizing any linearly ordered weight on ordered pairs.

On a finite vertex set, `G ↦ G.edgeFinset` maps the graphs between `F` and `H` bijectively onto
the finsets of pairs between `F.edgeFinset` and `H.edgeFinset`. Consequently a product or sum over
an interval of graphs, of a factor that depends on the graph only through its edge set, is one over
an interval of the Boolean lattice `Finset (Sym2 V)`, where the finset interval API applies.

Sums over all families of `k` vertices, possibly with repetitions, count adjacencies to a family of
independent uniform vertices: divided by the number of families, they are expected values.

## Main results

* `SimpleGraph.neighborSetFintypeOfFinite` — a `Fintype` structure on the neighbour sets of a graph
  on a finite vertex type, for local selection where decidable adjacency is unavailable.
* `SimpleGraph.card_commonNeighbors_eq_card_filter` — common neighbours counted by filtering
  vertices adjacent to both endpoints.
* `SimpleGraph.card_commonNeighbors_eq_one_iff` — two vertices have exactly one common neighbour
  if and only if exactly one vertex is adjacent to both.
* `SimpleGraph.exists_minimum_weight_edge` — a finite nonempty edge set has a minimum-weight edge.
* `SimpleGraph.exists_adj_forall_adj_le` — a finite nonempty edge set has an oriented edge
  maximizing a weight on ordered pairs.
* `SimpleGraph.Iso.sum_neighborFinset_comp` — neighbour sums commute with graph isomorphisms.
* `SimpleGraph.Iso.map_degree_univ` — graph isomorphisms preserve the multiset of degrees.
* `SimpleGraph.sum_neighborFinset_comm` — swapping the order of summation in a double sum over
  neighbours.
* `SimpleGraph.sum_card_forall_not_adj` — the number of vertices without a neighbour in a family of
  `k` vertices, summed over all such families.
* `SimpleGraph.sum_pow_card_adj` — the unnormalized probability generating function of the number of
  neighbours of one member of a family of vertices in that family.
* `SimpleGraph.filter_neighborFinset_eq_filter_adj` — the neighbours of `v` satisfying `p` are
  the vertices satisfying `p` that are adjacent to `v`.
* `SimpleGraph.card_filter_xor_adj_add_two_mul_card_commonNeighbors` — the vertices adjacent to
  exactly one of `v` and `w`, with twice the common neighbours, number `deg v + deg w`.
* `SimpleGraph.finite_setOf_exists_mem_and_mem` — in a locally finite graph only finitely many
  edges share a vertex with an edge of a finite set of edges.
* `SimpleGraph.edgeSet_fromEdgeSet_of_forall_not_isDiag` — a set of pairs with no diagonal pair
  is the edge set of the graph it generates.
* `SimpleGraph.edgeSet_fromEdgeSet_of_subset` — a set of edges of `G` is the edge set of the
  graph it generates.
* `SimpleGraph.edgeFinset_symmDiff` — the edge finset of `G₁ ∆ G₂` is
  `G₁.edgeFinset ∆ G₂.edgeFinset`.
* `SimpleGraph.degree_sup_of_disjoint` — degrees add over the union of edge-disjoint graphs.
* `SimpleGraph.degree_eq_degree_inf_add_degree_sdiff` — the degree in `G` is the degree in
  `G ⊓ H` plus the degree in `G \ H`.
* `SimpleGraph.degree_deleteEdges_add_degree_fromEdgeSet` — deleting a set of edges of `G`
  lowers each degree by the degree in the graph that these edges form.
* `SimpleGraph.sum_ncard_edgeSet_induce_compl_singleton` — summing edge counts over vertex
  deletions counts each edge once for every vertex other than its two endpoints.
* `SimpleGraph.card_edgeFinset_top_inter_sym2` — the complete graph has `(#s).choose 2` edges
  inside a finset `s` of vertices.
* `SimpleGraph.card_edgeFinset_eq_card_choose_two_iff` — a graph on `n` vertices is complete
  exactly when it has `n.choose 2` edges.
* `SimpleGraph.prod_filter_le_le_eq_prod_Icc_edgeFinset` and its additive version
  `SimpleGraph.sum_filter_le_le_eq_sum_Icc_edgeFinset` — a product (sum) over the graphs between
  `F` and `H` of a function of their edge finsets is the product (sum) of that function over
  `Finset.Icc F.edgeFinset H.edgeFinset`.
* `SimpleGraph.card_subtype_le_le` counts the graphs between comparable graphs when
  their edge sets differ by finitely many edges.
* `SimpleGraph.card_simpleGraph` counts all simple graphs on a finite vertex type.
* `SimpleGraph.card_ncard_edgeSet_eq` counts the graphs with a given number of edges.
* `SimpleGraph.exists_perm_preimage_edgeSet_eq_of_ncard_eq` relates two graphs with the same
  finite number of edges by a permutation of the pairs of distinct vertices.
* `SimpleGraph.vertexBoundary` — the vertex boundary (open exterior neighbourhood) of a finset
  of vertices, with `SimpleGraph.mem_vertexBoundary`, `SimpleGraph.disjoint_vertexBoundary`,
  `SimpleGraph.mem_or_mem_vertexBoundary`, `SimpleGraph.Iso.vertexBoundary_image`,
  `SimpleGraph.degree_add_one_le_card_add_card_vertexBoundary`,
  `SimpleGraph.vertexBoundary_compl_union_vertexBoundary_subset`, and
  `SimpleGraph.subset_compl_compl_union_vertexBoundary`.
-/

public section

open Finset
open scoped symmDiff

namespace SimpleGraph

variable {V K M : Type*}

/-- The neighbour sets of a graph on a finite vertex type are finite, from finiteness alone. This
is not an instance: with `DecidableRel G.Adj`, instance search finds the subtype `Fintype`
(`Subtype.fintype`), and the two structures are not definitionally equal. Files that need a
`Fintype` on neighbour sets without decidable adjacency select it as a local instance. It is
exposed because it is instance-reducible: statements elaborated with it as a local instance
record the unfolded `Fintype.ofFinite`, and importers must see the body to match them. -/
@[instance_reducible, expose]
noncomputable def neighborSetFintypeOfFinite [Finite V] (G : SimpleGraph V) (v : V) :
    Fintype (G.neighborSet v) :=
  Fintype.ofFinite _

/-- A subgraph of a locally finite graph is locally finite: each neighbour set lies in the finite
neighbour set of the larger graph. This is not an instance, since instance search cannot find the
hypothesis `H ≤ G`. -/
@[instance_reducible]
noncomputable def LocallyFinite.ofLE {H G : SimpleGraph V} (h : H ≤ G) [G.LocallyFinite] :
    H.LocallyFinite := fun v ↦
  have := Finite.Set.subset _ (neighborSet_mono h v)
  Fintype.ofFinite _

/-- The number of common neighbours is the number of vertices adjacent to both endpoints. -/
theorem card_commonNeighbors_eq_card_filter (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (v w : V) :
    Fintype.card (G.commonNeighbors v w) = #{u | G.Adj v u ∧ G.Adj w u} := by
  rw [Fintype.card_subtype]
  simp only [mem_commonNeighbors]

/-- Two vertices have exactly one common neighbour if and only if exactly one vertex is adjacent
to both. -/
theorem card_commonNeighbors_eq_one_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v w : V) : Fintype.card (G.commonNeighbors v w) = 1 ↔ ∃! u, G.Adj v u ∧ G.Adj w u := by
  rw [card_commonNeighbors_eq_card_filter, Fintype.existsUnique_iff_card_one]

/-- A graph with a finite nonempty edge set has an edge of minimum weight. -/
theorem exists_minimum_weight_edge (G : SimpleGraph V) [Finite G.edgeSet] (hG : G ≠ ⊥)
    [LinearOrder K] (w : Sym2 V → K) :
    ∃ u v, G.Adj u v ∧ ∀ e ∈ G.edgeSet, w s(u, v) ≤ w e := by
  let _ := Fintype.ofFinite G.edgeSet
  obtain ⟨e, he, hmin⟩ := G.edgeFinset.exists_min_image w (edgeFinset_nonempty.2 hG)
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact ⟨u, v, G.mem_edgeSet.1 (mem_edgeFinset.1 he), fun e he' ↦ hmin e (mem_edgeFinset.2 he')⟩

/-- A graph with a finite nonempty edge set has an edge `xy`, taken with an orientation, that
maximizes a weight `f x y` on ordered pairs among all edges. -/
theorem exists_adj_forall_adj_le (G : SimpleGraph V) [Finite G.edgeSet] (hG : G ≠ ⊥)
    [LinearOrder K] (f : V → V → K) : ∃ x y, G.Adj x y ∧ ∀ a b, G.Adj a b → f a b ≤ f x y := by
  -- Maximize the symmetric weight `max (f a b) (f b a)`, then orient the edge found.
  obtain ⟨u, v, huv, hmax⟩ := G.exists_minimum_weight_edge hG (K := Kᵒᵈ)
    (Sym2.lift ⟨fun a b ↦ OrderDual.toDual (max (f a b) (f b a)),
      fun a b ↦ by simp only [max_comm]⟩)
  have key (a b : V) (hab : G.Adj a b) : f a b ≤ max (f u v) (f v u) :=
    (le_max_left _ _).trans (OrderDual.toDual_le_toDual.1 (hmax s(a, b) hab))
  rcases le_total (f v u) (f u v) with h | h
  · exact ⟨u, v, huv, fun a b hab ↦ (key a b hab).trans_eq (max_eq_left h)⟩
  · exact ⟨v, u, huv.symm, fun a b hab ↦ (key a b hab).trans_eq (max_eq_right h)⟩

/-- Summing a pulled-back function over neighbours commutes with a graph isomorphism. -/
theorem Iso.sum_neighborFinset_comp {W R : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommMonoid R]
    (e : G ≃g H) (i : V) (a : W → R) :
    ∑ j ∈ G.neighborFinset i, a (e j) = ∑ j ∈ H.neighborFinset (e i), a j := by
  exact Finset.sum_equiv e.toEquiv
    (fun j ↦ by
      simpa only [mem_neighborFinset, RelIso.coe_fn_toEquiv] using e.map_adj_iff.symm)
    (fun _ _ ↦ by rw [RelIso.coe_fn_toEquiv])

/-- An isomorphism of finite simple graphs preserves the multiset of vertex degrees. -/
theorem Iso.map_degree_univ {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) :
    univ.val.map (fun v ↦ H.degree v) = univ.val.map (fun v ↦ G.degree v) := by
  exact (Multiset.map_univ_val_eq_of_equiv e.toEquiv (fun v ↦ (e.degree_eq v).symm)).symm

/-- **A sum over the oriented edges can be read from either endpoint.** Adjacency is symmetric, so
summing `F i j` over the neighbours `j` of each vertex `i` is summing it over the neighbours `i`
of each vertex `j`. -/
theorem sum_neighborFinset_comm (G : SimpleGraph V) [Fintype V] [G.LocallyFinite]
    [AddCommMonoid M] (F : V → V → M) :
    ∑ i, ∑ j ∈ G.neighborFinset i, F i j = ∑ j, ∑ i ∈ G.neighborFinset j, F i j :=
  sum_comm' fun i j ↦ by
    simp only [mem_univ, true_and, and_true, mem_neighborFinset]
    exact ⟨Adj.symm, Adj.symm⟩

/-- **Double counting over neighbourhoods.** Summing `f` over the neighbours of every vertex
counts `f v` once for each neighbour of `v`. -/
theorem sum_sum_neighborFinset (G : SimpleGraph V) [Fintype V] [G.LocallyFinite]
    [AddCommMonoid M] (f : V → M) :
    ∑ u, ∑ v ∈ G.neighborFinset u, f v = ∑ v, G.degree v • f v := by
  simp [G.sum_neighborFinset_comm fun _ v ↦ f v, sum_const, card_neighborFinset_eq_degree]

/-- The total, over all families `u` of `k` vertices, of the number of vertices without a neighbour
in `u`. Dividing by the number of families gives the expected number of such vertices for a family
of independent uniform vertices. -/
theorem sum_card_forall_not_adj (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    ∑ u : Fin k → V, #{x | ∀ i, ¬G.Adj x (u i)} = ∑ x, (Fintype.card V - G.degree x) ^ k := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← card_neighborFinset_eq_degree, ← card_compl, ← Fintype.card_piFinset_const,
    ← card_filter]
  congr 1
  ext u
  simp

/-- The sum, over all families `u` of `n + 1` vertices, of `q` to the number of indices `j` for
which `u j` is a neighbour of `u i`. Dividing by the number of families gives the probability
generating function of that number for a family of independent uniform vertices, and then
`q = exp t` gives its moment generating function. -/
theorem sum_pow_card_adj {R : Type*} [Ring R] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (q : R) {n : ℕ} (i : Fin (n + 1)) :
    ∑ u : Fin (n + 1) → V, q ^ #{j | G.Adj (u i) (u j)} =
      ∑ x, (Fintype.card V - (1 - q) * G.degree x) ^ n := by
  -- for a fixed value `x` of `u i`, the sum over the other members is an `n`-th power; `R` need not
  -- be commutative, so `Fintype.sum_pow` does not apply
  have hpow (x : V) (k : ℕ) : ∑ w : Fin k → V, q ^ #{j | G.Adj x (w j)} =
      (∑ y, if G.Adj x y then q else 1) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← (Fin.consEquiv fun _ ↦ V).sum_comp, Fintype.sum_prod_type, pow_succ', ← ih,
        sum_mul_sum]
      refine sum_congr rfl fun y _ ↦ sum_congr rfl fun w _ ↦ ?_
      rw [Fin.card_filter_univ_succ]
      split_ifs <;> simp_all [pow_succ']
  have hdeg (x : V) : ∑ y, (if G.Adj x y then q else 1) =
      (Fintype.card V : R) - (1 - q) * G.degree x := by
    rw [sum_ite_eq_card_nsmul_add, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree,
      card_univ, nsmul_one, nsmul_eq_mul, Nat.cast_comm, ← neg_sub 1 q, neg_mul, ← sub_eq_add_neg]
  rw [← (Fin.insertNthEquiv (fun _ ↦ V) i).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← hdeg, ← hpow]
  refine sum_congr rfl fun w _ ↦ ?_
  congr 1
  rw [card_filter, card_filter, Fin.sum_univ_succAbove _ i]
  simp

/-- The neighbours of `v` satisfying `p` are the vertices satisfying `p` that are adjacent to
`v`. -/
theorem filter_neighborFinset_eq_filter_adj (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → Prop) [DecidablePred p] (v : V) :
    {w ∈ G.neighborFinset v | p w} = ({w | p w} : Finset V).filter (G.Adj v) := by
  rw [neighborFinset_eq_filter, filter_filter, filter_filter]
  simp_rw [and_comm]

/-- In a finite graph, the vertices adjacent to exactly one of `v` and `w`, together with twice
the common neighbours of `v` and `w`, number `deg v + deg w`. -/
theorem card_filter_xor_adj_add_two_mul_card_commonNeighbors (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (v w : V) :
    #{u | Xor (G.Adj v u) (G.Adj w u)} + 2 * Fintype.card (G.commonNeighbors v w) =
      G.degree v + G.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    neighborFinset_eq_filter, Fintype.card_subtype]
  simp only [card_filter, mem_commonNeighbors, two_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases hv : G.Adj v u <;> by_cases hw : G.Adj w u <;> simp [hv, hw, xor_def]

/-- For a locally finite graph, only finitely many edges share a vertex with an edge of a finite
set `F`. -/
theorem finite_setOf_exists_mem_and_mem (G : SimpleGraph V) [G.LocallyFinite]
    (F : Finset G.edgeSet) :
    {e : G.edgeSet | ∃ f ∈ F, ∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)}.Finite := by
  classical
  have hv (v : V) : {e : G.edgeSet | v ∈ (e : Sym2 V)}.Finite :=
    Set.Finite.of_finite_image (f := fun e => (e : Sym2 V))
      ((G.incidenceSet v).toFinite.subset fun _ ⟨e, he, hee⟩ => hee ▸ ⟨e.property, he⟩)
      Subtype.val_injective.injOn
  refine ((F.finite_toSet.biUnion fun f _ => (f : Sym2 V).toFinset.finite_toSet.biUnion
    fun v _ => hv v)).subset ?_
  rintro e ⟨f, hf, v, hve, hvf⟩
  simp only [Set.mem_iUnion]
  exact ⟨f, hf, v, by simpa using hvf, hve⟩

/-- A set of pairs containing no diagonal pair is the edge set of the graph it generates. -/
theorem edgeSet_fromEdgeSet_of_forall_not_isDiag {s : Set (Sym2 V)}
    (hs : ∀ e ∈ s, ¬e.IsDiag) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  exact hs

/-- A set of pairs contained in the edges of a graph `G` carries no diagonal pair, so it is the
edge set of the graph it generates. -/
theorem edgeSet_fromEdgeSet_of_subset {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s :=
  edgeSet_fromEdgeSet_of_forall_not_isDiag fun _ he ↦ not_isDiag_of_mem_edgeSet G (hs he)

/-- The edge finset of `G₁ ∆ G₂` is the symmetric difference of their edge finsets. -/
@[simp]
theorem edgeFinset_symmDiff {G₁ G₂ : SimpleGraph V} [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    [Fintype (edgeSet (G₁ ∆ G₂))] [DecidableEq V] :
    (G₁ ∆ G₂).edgeFinset = G₁.edgeFinset ∆ G₂.edgeFinset := by
  ext e
  simp only [mem_edgeFinset, edgeSet_symmDiff, Finset.mem_symmDiff, Set.mem_symmDiff]

/-- In the union of two edge-disjoint graphs, the degree of a vertex is the sum of its degrees in
the two graphs. -/
theorem degree_sup_of_disjoint {G₁ G₂ : SimpleGraph V} (v : V)
    [Fintype ((G₁ ⊔ G₂).neighborSet v)] [Fintype (G₁.neighborSet v)] [Fintype (G₂.neighborSet v)]
    (h : Disjoint G₁ G₂) : (G₁ ⊔ G₂).degree v = G₁.degree v + G₂.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint _ h,
    card_disjUnion]

/-- The degree of a vertex in `G` is its degree in `G ⊓ H` plus its degree in `G \ H`. -/
theorem degree_eq_degree_inf_add_degree_sdiff {G H : SimpleGraph V} (v : V)
    [Fintype (G.neighborSet v)] [Fintype ((G ⊓ H).neighborSet v)]
    [Fintype ((G \ H).neighborSet v)] :
    G.degree v = (G ⊓ H).degree v + (G \ H).degree v := by
  have hG : G ⊓ H ⊔ G \ H = G := sup_inf_sdiff G H
  have : Fintype ((G ⊓ H ⊔ G \ H).neighborSet v) :=
    ((G.neighborSet v).toFinite.subset (neighborSet_mono hG.le v)).fintype
  have hsum := degree_sup_of_disjoint v (disjoint_inf_sdiff (x := G) (y := H))
  -- Degrees as cardinalities of neighbour sets do not depend on the `Fintype` instances.
  simp only [← ncard_neighborSet, hG] at hsum ⊢
  exact hsum

/-- Deleting a set `s` of edges of `G` lowers the degree of a vertex by its degree in the graph
that the edges of `s` form. -/
theorem degree_deleteEdges_add_degree_fromEdgeSet {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) (v : V) [Fintype (G.neighborSet v)]
    [Fintype ((G.deleteEdges s).neighborSet v)] [Fintype ((fromEdgeSet s).neighborSet v)] :
    (G.deleteEdges s).degree v + (fromEdgeSet s).degree v = G.degree v := by
  have hG : G.deleteEdges s ⊔ fromEdgeSet s = G :=
    sdiff_sup_cancel ((fromEdgeSet_le (G := G)).mpr fun e he ↦ hs he.1)
  have hdisj : Disjoint (G.deleteEdges s) (fromEdgeSet s) := disjoint_sdiff_self_left
  have : Fintype ((G.deleteEdges s ⊔ fromEdgeSet s).neighborSet v) :=
    ((G.neighborSet v).toFinite.subset (neighborSet_mono hG.le v)).fintype
  have hsum := degree_sup_of_disjoint v hdisj
  -- Degrees as cardinalities of neighbour sets do not depend on the `Fintype` instances.
  simp only [← ncard_neighborSet, hG] at hsum ⊢
  exact hsum.symm

/-- On a finite vertex type, summing the edge counts of the vertex-deleted induced subgraphs
counts each edge once for every vertex other than its two endpoints. -/
theorem sum_ncard_edgeSet_induce_compl_singleton [Fintype V] (G : SimpleGraph V) :
    (∑ v : V, (G.induce ({v}ᶜ : Set V)).edgeSet.ncard) =
      (Fintype.card V - 2) * G.edgeSet.ncard := by
  classical
  simp only [← coe_edgeFinset, Set.ncard_coe_finset]
  simp_rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  rw [Finset.sum_tsub_distrib _ (fun v _ ↦ G.degree_le_card_edgeFinset v),
    G.sum_degrees_eq_twice_card_edges]
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.sub_mul]

section VertexBoundary

/-- The vertex boundary (open exterior neighbourhood) of a finset `S` of vertices: the vertices
outside `S` that have a neighbour in `S`. -/
def vertexBoundary (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite] (S : Finset V) :
    Finset V :=
  S.biUnion (fun x ↦ G.neighborFinset x) \ S

/-- Unfolding lemma for `SimpleGraph.vertexBoundary`. -/
theorem vertexBoundary_def (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite] (S : Finset V) :
    G.vertexBoundary S = S.biUnion (fun x ↦ G.neighborFinset x) \ S := (rfl)

@[simp]
theorem mem_vertexBoundary [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {S : Finset V} {y : V} :
    y ∈ G.vertexBoundary S ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y := by
  simp only [vertexBoundary, mem_sdiff, mem_biUnion, mem_neighborFinset, and_comm]

/-- A finset of vertices is disjoint from its vertex boundary. -/
theorem disjoint_vertexBoundary [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (S : Finset V) : Disjoint S (G.vertexBoundary S) :=
  disjoint_sdiff

/-- Every neighbour of a vertex in `S` lies either in `S` or in the vertex boundary of `S`. -/
theorem mem_or_mem_vertexBoundary [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {S : Finset V} {x y : V} (hx : x ∈ S) (hxy : G.Adj x y) :
    y ∈ S ∨ y ∈ G.vertexBoundary S := by
  by_cases hy : y ∈ S
  · exact .inl hy
  · exact .inr (mem_vertexBoundary.2 ⟨hy, x, hx, hxy⟩)

/-- A graph isomorphism commutes with taking the vertex boundary of a finset of vertices. -/
theorem Iso.vertexBoundary_image {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (φ : G ≃g H) (S : Finset V) :
    H.vertexBoundary (S.image φ) = (G.vertexBoundary S).image φ := by
  ext y
  obtain ⟨y, rfl⟩ := φ.surjective y
  simp only [φ.injective.mem_finset_image, mem_vertexBoundary, mem_image]
  constructor
  · rintro ⟨h, _, ⟨x, hx, rfl⟩, hxy⟩
    exact ⟨h, x, hx, φ.map_adj_iff.1 hxy⟩
  · rintro ⟨h, x, hx, hxy⟩
    exact ⟨h, φ x, ⟨x, hx, rfl⟩, φ.map_adj_iff.2 hxy⟩

/-- Every neighbour of a vertex `x ∈ S` lies in `S \ {x}` or in `G.vertexBoundary S`, so
`G.degree x + 1 ≤ #S + #(G.vertexBoundary S)`. -/
theorem degree_add_one_le_card_add_card_vertexBoundary [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {S : Finset V} {x : V} (hx : x ∈ S) :
    G.degree x + 1 ≤ #S + #(G.vertexBoundary S) := by
  have hsub : G.neighborFinset x ⊆ S.erase x ∪ G.vertexBoundary S := fun y hy ↦ by
    rw [mem_neighborFinset] at hy
    rcases mem_or_mem_vertexBoundary hx hy with h | h
    · exact mem_union_left _ (mem_erase.2 ⟨hy.ne', h⟩)
    · exact mem_union_right _ h
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree, card_erase_of_mem hx] at h1
  have := card_pos.2 ⟨x, hx⟩
  omega

/-- The vertex boundary of the empty set is empty. -/
@[simp]
theorem vertexBoundary_empty [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] :
    G.vertexBoundary ∅ = ∅ := by
  ext; simp [mem_vertexBoundary]

/-- The vertex boundary of a singleton `{v}` is the neighbourhood of `v`. -/
@[simp]
theorem vertexBoundary_singleton [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    G.vertexBoundary {v} = G.neighborFinset v := by
  ext y
  simp only [mem_vertexBoundary, mem_singleton, exists_eq_left, mem_neighborFinset]
  exact ⟨And.right, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩

/-- The vertex boundary of a singleton `{v}` has `G.degree v` elements. -/
theorem card_vertexBoundary_singleton [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) : #(G.vertexBoundary {v}) = G.degree v := by
  rw [vertexBoundary_singleton, card_neighborFinset_eq_degree]

end VertexBoundary

variable [Fintype V] [DecidableEq V]

/-- Deleting a vertex `v` lowers the degree of each other vertex `x` by one when `x` is adjacent
to `v`, and leaves it unchanged otherwise. -/
theorem degree_induce_compl_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (x : ({v}ᶜ : Set V)) :
    (G.induce ({v}ᶜ : Set V)).degree x = G.degree x - if G.Adj x v then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_map (.subtype _), map_neighborFinset_induce]
  split_ifs with h <;> simp [← sdiff_eq_inter_compl, card_sdiff_of_subset, h]

/-- On a finite vertex type, the edges of the complete graph with both ends in a finset `s` of
vertices are the `(#s).choose 2` pairs of distinct elements of `s`. -/
theorem card_edgeFinset_top_inter_sym2 (s : Finset V) :
    #((⊤ : SimpleGraph V).edgeFinset ∩ s.sym2) = (#s).choose 2 := by
  rw [← card_sym2_filter_not_isDiag]
  congr 1
  ext e
  simp [and_comm]

omit [DecidableEq V] in
/-- **A graph is complete exactly when it has `C(n, 2)` edges**, `n` the number of vertices. -/
theorem card_edgeFinset_eq_card_choose_two_iff {G : SimpleGraph V} [Fintype G.edgeSet] :
    #G.edgeFinset = (Fintype.card V).choose 2 ↔ G = ⊤ := by
  classical
  refine ⟨fun h ↦ edgeFinset_inj.1 (eq_of_subset_of_card_le (edgeFinset_mono le_top) ?_),
    fun h ↦ ?_⟩
  · rw [card_edgeFinset_top_eq_card_choose_two, h]
  · subst h
    -- `convert` identifies the given `Fintype` instance on the edge set of `⊤` with the canonical
    -- one used by `card_edgeFinset_top_eq_card_choose_two`.
    convert card_edgeFinset_top_eq_card_choose_two (V := V)

variable [CommMonoid M]

/-- Multiplying a function of the edge finset over the graphs between `F` and `H` is multiplying
it over the edge finsets between theirs. -/
@[to_additive /-- Summing a function of the edge finset over the graphs between `F` and `H` is
summing it over the edge finsets between theirs. -/]
theorem prod_filter_le_le_eq_prod_Icc_edgeFinset (F H : SimpleGraph V)
    [DecidablePred fun G : SimpleGraph V ↦ F ≤ G ∧ G ≤ H]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (f : Finset (Sym2 V) → M) :
    ∏ G with F ≤ G ∧ G ≤ H, f G.edgeFinset = ∏ s ∈ Icc F.edgeFinset H.edgeFinset, f s := by
  -- An edge set below `H.edgeFinset` carries no diagonal pair, so it is the edge set of a graph.
  have hset : ∀ s ∈ Icc F.edgeFinset H.edgeFinset,
      (fromEdgeSet (s : Set (Sym2 V))).edgeFinset = s := fun s hs ↦ coe_injective <| by
    rw [coe_edgeFinset, edgeSet_fromEdgeSet_of_subset fun e he ↦
      mem_edgeFinset.1 ((mem_Icc.1 hs).2 (mem_coe.1 he))]
  refine prod_nbij' (fun G ↦ G.edgeFinset) (fun s ↦ fromEdgeSet (s : Set (Sym2 V)))
    (fun G hG ↦ ?_) (fun s hs ↦ ?_) (fun G _ ↦ ?_) hset (fun G _ ↦ rfl)
  · simpa [edgeFinset_subset_edgeFinset] using hG
  · refine mem_coe.2 ((mem_filter_univ _).2 ?_)
    rw [← edgeFinset_subset_edgeFinset, ← edgeFinset_subset_edgeFinset, hset s hs]
    exact mem_Icc.1 hs
  · rw [coe_edgeFinset, fromEdgeSet_edgeSet]

omit [Fintype V] [DecidableEq V] in
/-- If `F ≤ H` and only finitely many edges of `H` are missing from `F`, each of those
edges can be chosen independently to form a graph between them. -/
theorem card_subtype_le_le {F H : SimpleGraph V} [Finite ↥(H.edgeSet \ F.edgeSet)] (h : F ≤ H) :
    Nat.card {G : SimpleGraph V // F ≤ G ∧ G ≤ H} = 2 ^ (H.edgeSet \ F.edgeSet).ncard := by
  rw [← Set.ncard_ofPred, ← Set.ncard_powerset (H.edgeSet \ F.edgeSet)]
  refine Set.ncard_congr (fun G _ ↦ G.edgeSet \ F.edgeSet) ?_ ?_ ?_
  · intro G hG
    exact Set.mem_powerset (Set.sdiff_subset_sdiff_left (edgeSet_mono (Set.mem_ofPred.mp hG).2))
  · intro G K hG hK he
    exact edgeSet_inj.mp ((sdiff_left_inj (edgeSet_mono (Set.mem_ofPred.mp hG).1)
      (edgeSet_mono (Set.mem_ofPred.mp hK).1)).mp he)
  · intro s hs
    rw [Set.mem_powerset_iff] at hs
    have hsub := Set.union_subset (hs.trans Set.sdiff_subset) (edgeSet_mono h)
    have he := edgeSet_fromEdgeSet_of_subset hsub
    refine ⟨fromEdgeSet (s ∪ F.edgeSet), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet, ← edgeSet_subset_edgeSet, he]
      exact ⟨Set.subset_union_right, hsub⟩
    · rw [he, Set.union_sdiff_right, (Set.disjoint_sdiff_left.mono_left hs).sdiff_eq_left]

omit [Fintype V] [DecidableEq V] in
/-- There are `2 ^ (n.choose 2)` simple graphs on a fixed set of `n` vertices. -/
theorem card_simpleGraph [Finite V] :
    Nat.card (SimpleGraph V) = 2 ^ (Nat.card V).choose 2 := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card (α := V), ← card_edgeFinset_top_eq_card_choose_two]
  simpa [Nat.card_subtype_true, ← Set.ncard_coe_finset] using
    card_subtype_le_le (F := ⊥) (H := (⊤ : SimpleGraph V)) bot_le

omit [Fintype V] [DecidableEq V] in
/-- On a finite set of vertices, a graph with `m` edges is a choice of `m` of the pairs of distinct
vertices. -/
theorem card_ncard_edgeSet_eq [Finite V] (m : ℕ) :
    Nat.card {G : SimpleGraph V // G.edgeSet.ncard = m} = ((Nat.card V).choose 2).choose m := by
  classical
  have := Fintype.ofFinite V
  rw [← Sym2.ncard_diagSet_compl, Set.ncard_eq_toFinset_card', ← card_powersetCard,
    ← Set.ncard_ofPred, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun G _ ↦ G.edgeSet.toFinset) (fun G hG ↦ ?_) (fun G H _ _ h ↦ ?_)
    fun s hs ↦ ?_
  · rw [mem_coe, mem_powersetCard, Set.toFinset_subset_toFinset, ← Set.ncard_eq_toFinset_card']
    exact ⟨G.edgeSet_subset_compl_diagSet, hG⟩
  · exact edgeSet_inj.1 (Set.toFinset_inj.1 h)
  · rw [mem_coe, mem_powersetCard, ← coe_subset, Set.coe_toFinset] at hs
    have hE : (fromEdgeSet (s : Set (Sym2 V))).edgeSet = s :=
      edgeSet_fromEdgeSet_of_forall_not_isDiag fun e he ↦ hs.1 he
    exact ⟨fromEdgeSet s, by rw [Set.mem_ofPred_eq, hE, Set.ncard_coe_finset, hs.2], by simp [hE]⟩

omit [Fintype V] [DecidableEq V] in
/-- Two graphs with the same finite number of edges are related by a permutation of the pairs of
distinct vertices. The permutation need not come from one of the vertices. -/
theorem exists_perm_preimage_edgeSet_eq_of_ncard_eq {G H : SimpleGraph V} [Finite G.edgeSet]
    [Finite H.edgeSet] (h : G.edgeSet.ncard = H.edgeSet.ncard) :
    ∃ τ : Equiv.Perm (Sym2 V), (∀ e, (τ e).IsDiag ↔ e.IsDiag) ∧
      τ ⁻¹' H.edgeSet = G.edgeSet := by
  obtain ⟨b⟩ : Nonempty (G.edgeSet ≃ H.edgeSet) := Finite.card_eq.1 h
  obtain ⟨τ, hτ, hτb⟩ := TauCeti.exists_perm_apply_eq_of_eq_iff Sym2.IsDiag
    (a := ((↑) : G.edgeSet → Sym2 V)) (b := fun e ↦ (b e : Sym2 V))
    (fun _ _ ↦ by rw [Subtype.coe_inj, Subtype.coe_inj, b.injective.eq_iff])
    fun e ↦ propext <| iff_of_false (G.not_isDiag_of_mem_edgeSet e.property)
      (H.not_isDiag_of_mem_edgeSet (b e).property)
  refine ⟨τ, fun e ↦ iff_of_eq (hτ e), (Set.eq_of_subset_of_ncard_le (fun e he ↦ ?_) ?_
    (H.edgeSet.toFinite.preimage τ.injective.injOn)).symm⟩
  · rw [Set.mem_preimage, hτb ⟨e, he⟩]
    exact (b ⟨e, he⟩).property
  · rw [Set.ncard_def, Set.encard_preimage_of_bijective τ.bijective, ← Set.ncard_def, h]

/-- The vertex boundary of the exterior `(S ∪ G.vertexBoundary S)ᶜ` lies in
`G.vertexBoundary S`. -/
theorem vertexBoundary_compl_union_vertexBoundary_subset (G : SimpleGraph V) [G.LocallyFinite]
    (S : Finset V) : G.vertexBoundary (S ∪ G.vertexBoundary S)ᶜ ⊆ G.vertexBoundary S := by
  intro y hy
  obtain ⟨hy, z, hz, hzy⟩ := mem_vertexBoundary.1 hy
  simp only [mem_compl, mem_union, not_or] at hy hz
  by_contra hyN
  exact hy ⟨fun hyS ↦ hz.2 (mem_vertexBoundary.2 ⟨hz.1, y, hyS, hzy.symm⟩), hyN⟩

/-- Every vertex of `S` lies in the exterior of the exterior `(S ∪ G.vertexBoundary S)ᶜ`. -/
theorem subset_compl_compl_union_vertexBoundary (G : SimpleGraph V) [G.LocallyFinite]
    (S : Finset V) :
    S ⊆ ((S ∪ G.vertexBoundary S)ᶜ ∪ G.vertexBoundary (S ∪ G.vertexBoundary S)ᶜ)ᶜ := fun x hx ↦ by
  simp only [mem_compl, mem_union, not_or]
  exact ⟨fun h ↦ h.1 hx, fun h ↦
    Finset.disjoint_left.1 (G.disjoint_vertexBoundary S) hx
      (G.vertexBoundary_compl_union_vertexBoundary_subset S h)⟩

/-- The vertex boundary of the whole vertex set is empty. -/
@[simp]
theorem vertexBoundary_univ (G : SimpleGraph V) [G.LocallyFinite] :
    G.vertexBoundary univ = ∅ := by
  ext; simp [mem_vertexBoundary]

end SimpleGraph
