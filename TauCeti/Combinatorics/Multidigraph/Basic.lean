/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Finite multidigraphs

A `MultiDiGraph V E` is a finite set of vertices `vertices : Finset V`, a finite set of edges
`edges : Finset E` and an edge map `edgeMap : edges → V × V` sending every edge to its ordered pair
of endpoints, which lie in `vertices`. Elements of `E` that are not edges have no endpoints, so two
multidigraphs are equal as soon as their vertices, edges and endpoints agree
(`TauCeti.MultiDiGraph.ext`). Sets of edges are finsets of the subtype `G.edges`. Distinct edges
with the same endpoints remain distinct, so parallel edges are counted with their multiplicities.
Edges are directed from the first to the second endpoint; a loop at `v` is an edge with both
endpoints `v`.

We define in- and out-degrees, regularity (every vertex has in- and out-degree `r`), the set and
the multiset of out-neighbours of a vertex or a vertex set, the edges leaving a vertex set and the
number of edges between two vertex sets, the adjacency matrix (entries counting parallel edges)
and the random-walk matrix (rows of the adjacency matrix normalized by the out-degree, with a `1`
on the diagonal of each zero row). A simple graph becomes a symmetric multidigraph with one edge
per dart. Finally we define vertex expansion and bipartite vertex expansion.

## Main definitions

* `TauCeti.MultiDiGraph`: finite multidigraphs with an explicit edge type.
* `MultiDiGraph.outDegree`, `MultiDiGraph.inDegree`, `MultiDiGraph.IsRegularOfDegree`,
  `MultiDiGraph.IsRegular`.
* `MultiDiGraph.neighbourhood`, `MultiDiGraph.neighbourhoodOfSet`,
  `MultiDiGraph.neighbourhoodAsMultiset`, `MultiDiGraph.neighbourhoodOfSetAsMultiset`,
  `MultiDiGraph.cut`, `MultiDiGraph.eST`.
* `MultiDiGraph.adjacencyMatrix`, `MultiDiGraph.randomWalkMatrix`.
* `SimpleGraph.toMultiDiGraph`: a simple graph as a multidigraph, one edge per dart.
* `MultiDiGraph.IsVertexExpander`, `MultiDiGraph.IsBipartiteWithLeft`,
  `MultiDiGraph.IsBalancedLeftRegularBipartite`, `MultiDiGraph.IsBipartiteVertexExpander`.

## Main results

* `MultiDiGraph.ext`: extensionality in the vertices, the edges and their endpoints.
* `MultiDiGraph.sum_outDegree`, `MultiDiGraph.sum_inDegree`: both degree sums count the edges.
* `MultiDiGraph.sum_adjacencyMatrix_row`, `MultiDiGraph.sum_adjacencyMatrix_col`: the row sums
  of the adjacency matrix are the out-degrees and its column sums the in-degrees, and
  `MultiDiGraph.isRegularOfDegree_iff_sum_adjacencyMatrix` characterizes regularity by them.
* `MultiDiGraph.randomWalkMatrix_mem_rowStochastic`: the random-walk matrix is row stochastic;
  `MultiDiGraph.randomWalkMatrix_mem_colStochastic`: for a regular multidigraph it is also column
  stochastic, and `MultiDiGraph.randomWalkMatrix_apply_of_isRegularOfDegree` gives its rows at
  the vertices as the adjacency rows divided by the degree.
* `MultiDiGraph.card_neighbourhoodOfSetAsMultiset`: the multiset neighbourhood of a set has the
  sum of the out-degrees as its size, and `MultiDiGraph.card_neighbourhoodOfSet_le` bounds the
  neighbourhood by it.
* `MultiDiGraph.count_neighbourhoodAsMultiset`, `MultiDiGraph.count_neighbourhoodOfSetAsMultiset`:
  the multiplicities in the multiset neighbourhoods are the entries of the adjacency matrix and
  their sums over the vertex set; `MultiDiGraph.mem_neighbourhoodAsMultiset` and
  `MultiDiGraph.mem_neighbourhoodOfSetAsMultiset` give their members.
* `SimpleGraph.toMultiDiGraph_adjacencyMatrix`, `SimpleGraph.toMultiDiGraph_outDegree`,
  `SimpleGraph.toMultiDiGraph_inDegree`, `SimpleGraph.toMultiDiGraph_isRegularOfDegree`: the
  multidigraph of a simple graph has the same adjacency matrix and degrees.

## References

* S. P. Vadhan, *Pseudorandomness*, Chapter 4 (Expander graphs), lecture notes, Harvard, 2009,
  Definition 4.1 (vertex expansion, here with outgoing neighbourhoods).
* *Formalising Expander Graphs*, notes accompanying the Lean repository LeanExpanderGraph
  <https://github.com/sjh227/LeanExpanderGraph>, Definition 27 (bipartite vertex expansion); the
  multidigraph carrier and the expansion predicates follow that repository.
-/

public section

namespace TauCeti

open Finset

/-- A finite directed multigraph: a finite set of vertices, a finite set of edges, and a map
sending each edge to its ordered pair of endpoints, which are vertices. The map is defined only on
the edges, so elements of `E` outside `edges` carry no endpoints. -/
structure MultiDiGraph (V E : Type*) where
  /-- graph vertices -/
  vertices : Finset V
  /-- graph edges -/
  edges : Finset E
  /-- map from each edge to the vertices it connects -/
  edgeMap : edges → V × V
  /-- both endpoints of every edge are vertices -/
  edgesValid : ∀ e, edgeMap e ∈ vertices ×ˢ vertices

namespace MultiDiGraph

variable {V E : Type*} (G : MultiDiGraph V E)

/-- Two multidigraphs are equal if they have the same vertices, the same edges and the same
endpoints of every edge. -/
@[ext]
theorem ext {G H : MultiDiGraph V E} (hvertices : G.vertices = H.vertices)
    (hedges : G.edges = H.edges)
    (hedgeMap : ∀ e (hG : e ∈ G.edges) (hH : e ∈ H.edges),
      G.edgeMap ⟨e, hG⟩ = H.edgeMap ⟨e, hH⟩) : G = H := by
  obtain ⟨vG, eG, mG, hG⟩ := G
  obtain ⟨vH, eH, mH, hH⟩ := H
  obtain rfl : vG = vH := hvertices
  obtain rfl : eG = eH := hedges
  obtain rfl : mG = mH := funext fun e ↦ hedgeMap e e.property e.property
  rfl

/-! ### Degrees and regularity -/

section Degree

variable [DecidableEq V]

/-- The outgoing edges of a vertex: the edges whose first endpoint is that vertex. -/
def incidentOutEdges (v : V) : Finset G.edges :=
  {e | (G.edgeMap e).fst = v}

/-- The out-degree of a vertex: the number of its outgoing edges, with multiplicity. -/
def outDegree (v : V) : ℕ := #(G.incidentOutEdges v)

/-- The incoming edges of a vertex: the edges whose second endpoint is that vertex. -/
def incidentInEdges (v : V) : Finset G.edges :=
  {e | (G.edgeMap e).snd = v}

/-- The in-degree of a vertex: the number of its incoming edges, with multiplicity. -/
def inDegree (v : V) : ℕ := #(G.incidentInEdges v)

/-- A multidigraph is regular of degree `r` if every vertex has in-degree and out-degree `r`. -/
def IsRegularOfDegree (r : ℕ) : Prop := ∀ v ∈ G.vertices, (G.outDegree v = r) ∧ (G.inDegree v = r)

/-- A multidigraph is regular if it is regular of some degree. -/
def IsRegular : Prop := ∃ r : ℕ, G.IsRegularOfDegree r

variable {G}

/-- The outgoing edges of `v` are the edges with first endpoint `v`. -/
@[simp]
theorem mem_incidentOutEdges {v : V} {e : G.edges} :
    e ∈ G.incidentOutEdges v ↔ (G.edgeMap e).fst = v := by
  simp [incidentOutEdges]

/-- The incoming edges of `v` are the edges with second endpoint `v`. -/
@[simp]
theorem mem_incidentInEdges {v : V} {e : G.edges} :
    e ∈ G.incidentInEdges v ↔ (G.edgeMap e).snd = v := by
  simp [incidentInEdges]

variable (G) in
/-- The out-degree is the number of outgoing edges. -/
theorem outDegree_def (v : V) : G.outDegree v = #(G.incidentOutEdges v) := (rfl)

variable (G) in
/-- The in-degree is the number of incoming edges. -/
theorem inDegree_def (v : V) : G.inDegree v = #(G.incidentInEdges v) := (rfl)

/-- Regularity of degree `r`: every vertex has out-degree and in-degree `r`. -/
theorem isRegularOfDegree_iff {r : ℕ} :
    G.IsRegularOfDegree r ↔ ∀ v ∈ G.vertices, G.outDegree v = r ∧ G.inDegree v = r := Iff.rfl

/-- A regular multidigraph is regular of some degree. -/
theorem isRegular_iff : G.IsRegular ↔ ∃ r : ℕ, G.IsRegularOfDegree r := Iff.rfl

/-- The out-degrees of the vertices sum to the number of edges. -/
theorem sum_outDegree : ∑ v ∈ G.vertices, G.outDegree v = #G.edges := by
  simp only [outDegree_def, incidentOutEdges]
  rw [← Fintype.card_coe G.edges, ← card_univ]
  exact (card_eq_sum_card_fiberwise fun e _ => (mem_product.1 (G.edgesValid e)).1).symm

/-- The in-degrees of the vertices sum to the number of edges. -/
theorem sum_inDegree : ∑ v ∈ G.vertices, G.inDegree v = #G.edges := by
  simp only [inDegree_def, incidentInEdges]
  rw [← Fintype.card_coe G.edges, ← card_univ]
  exact (card_eq_sum_card_fiberwise fun e _ => (mem_product.1 (G.edgesValid e)).2).symm

/-- A vertex outside the vertex set has no outgoing edges. -/
theorem outDegree_eq_zero_of_notMem {v : V} (hv : v ∉ G.vertices) : G.outDegree v = 0 := by
  rw [outDegree_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  obtain rfl := mem_incidentOutEdges.1 he
  exact hv (mem_product.1 (G.edgesValid e)).1

/-- A vertex outside the vertex set has no incoming edges. -/
theorem inDegree_eq_zero_of_notMem {v : V} (hv : v ∉ G.vertices) : G.inDegree v = 0 := by
  rw [inDegree_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  obtain rfl := mem_incidentInEdges.1 he
  exact hv (mem_product.1 (G.edgesValid e)).2

end Degree

/-! ### Neighbourhoods and cuts -/

section Neighbourhood

variable [DecidableEq V]

/-- The (outgoing) neighbourhood of a vertex: the set of second endpoints of its outgoing
edges. -/
def neighbourhood (v : V) : Finset V :=
  (G.incidentOutEdges v).image fun e ↦ (G.edgeMap e).snd

/-- The (outgoing) neighbourhood of a set of vertices: the union of their neighbourhoods. -/
def neighbourhoodOfSet (vs : Finset V) : Finset V := vs.biUnion G.neighbourhood

/-- The cut of a vertex set `S`: the edges from `S` to the other vertices. -/
def cut (S : Finset V) : Finset G.edges :=
  {e | (G.edgeMap e).fst ∈ S ∧ (G.edgeMap e).snd ∈ G.vertices \ S}

/-- The number of edges from a vertex set `S` to a vertex set `T`. -/
def eST (S : Finset V) (T : Finset V) : ℕ :=
  #{e | (G.edgeMap e).fst ∈ S ∧ (G.edgeMap e).snd ∈ T}

/-- The neighbourhood of a vertex as a multiset: the second endpoints of its outgoing edges,
each with its multiplicity. -/
def neighbourhoodAsMultiset (v : V) : Multiset V :=
  (G.incidentOutEdges v).val.map fun e ↦ (G.edgeMap e).snd

/-- The neighbourhood of a set of vertices as a multiset: the sum of the multiset neighbourhoods
of its vertices. -/
def neighbourhoodOfSetAsMultiset (vs : Finset V) : Multiset V :=
  vs.val.bind G.neighbourhoodAsMultiset

variable {G}

/-- The neighbours of `v` are the second endpoints of the edges starting at `v`. -/
@[simp]
theorem mem_neighbourhood {v w : V} :
    w ∈ G.neighbourhood v ↔ ∃ e, G.edgeMap e = (v, w) := by
  simp only [neighbourhood, mem_image, mem_incidentOutEdges, Prod.ext_iff]

/-- The neighbours of a vertex set are the neighbours of its vertices. -/
@[simp]
theorem mem_neighbourhoodOfSet {vs : Finset V} {w : V} :
    w ∈ G.neighbourhoodOfSet vs ↔ ∃ v ∈ vs, w ∈ G.neighbourhood v :=
  mem_biUnion

/-- The empty set has no neighbours. -/
@[simp]
theorem neighbourhoodOfSet_empty : G.neighbourhoodOfSet ∅ = ∅ :=
  Finset.biUnion_empty

/-- The neighbours of a singleton are the neighbours of its vertex. -/
@[simp]
theorem neighbourhoodOfSet_singleton (v : V) : G.neighbourhoodOfSet {v} = G.neighbourhood v :=
  Finset.singleton_biUnion

/-- The neighbourhood of a union is the union of the neighbourhoods. -/
theorem neighbourhoodOfSet_union (vs ws : Finset V) :
    G.neighbourhoodOfSet (vs ∪ ws) = G.neighbourhoodOfSet vs ∪ G.neighbourhoodOfSet ws :=
  Finset.union_biUnion

/-- Neighbours are vertices. -/
theorem neighbourhood_subset_vertices (v : V) : G.neighbourhood v ⊆ G.vertices := by
  intro w hw
  obtain ⟨e, hev⟩ := mem_neighbourhood.1 hw
  have := (mem_product.1 (G.edgesValid e)).2
  rwa [hev] at this

/-- Neighbours of a vertex set are vertices. -/
theorem neighbourhoodOfSet_subset_vertices (vs : Finset V) :
    G.neighbourhoodOfSet vs ⊆ G.vertices :=
  biUnion_subset.2 fun v _ => neighbourhood_subset_vertices v

/-- The neighbourhood of a vertex set is monotone in the set. -/
@[gcongr]
theorem neighbourhoodOfSet_mono {vs ws : Finset V} (h : vs ⊆ ws) :
    G.neighbourhoodOfSet vs ⊆ G.neighbourhoodOfSet ws :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- The multiset neighbourhood of `v` has the out-degree of `v` as its size. -/
@[simp]
theorem card_neighbourhoodAsMultiset (v : V) :
    Multiset.card (G.neighbourhoodAsMultiset v) = G.outDegree v :=
  Multiset.card_map _ _

/-- The distinct members of the multiset neighbourhood form the neighbourhood. -/
@[simp]
theorem toFinset_neighbourhoodAsMultiset (v : V) :
    (G.neighbourhoodAsMultiset v).toFinset = G.neighbourhood v := by
  simp [neighbourhoodAsMultiset, neighbourhood, Finset.image]

/-- The members of the multiset neighbourhood are the neighbours. -/
@[simp]
theorem mem_neighbourhoodAsMultiset {v w : V} :
    w ∈ G.neighbourhoodAsMultiset v ↔ w ∈ G.neighbourhood v := by
  rw [← Multiset.mem_toFinset, toFinset_neighbourhoodAsMultiset]

/-- A vertex has at most as many distinct neighbours as outgoing edges. -/
theorem card_neighbourhood_le_outDegree (v : V) : #(G.neighbourhood v) ≤ G.outDegree v :=
  card_image_le

/-- The multiset neighbourhood of a vertex set has the sum of the out-degrees as its size. -/
@[simp]
theorem card_neighbourhoodOfSetAsMultiset (vs : Finset V) :
    Multiset.card (G.neighbourhoodOfSetAsMultiset vs) = ∑ v ∈ vs, G.outDegree v := by
  rw [neighbourhoodOfSetAsMultiset, Multiset.card_bind, Finset.sum_eq_multiset_sum]
  simp only [Function.comp_def, card_neighbourhoodAsMultiset]

/-- The distinct members of the multiset neighbourhood of a vertex set form its
neighbourhood. -/
@[simp]
theorem toFinset_neighbourhoodOfSetAsMultiset (vs : Finset V) :
    (G.neighbourhoodOfSetAsMultiset vs).toFinset = G.neighbourhoodOfSet vs := by
  ext w
  simp [neighbourhoodOfSetAsMultiset]

/-- The members of the multiset neighbourhood of a vertex set are its neighbours. -/
@[simp]
theorem mem_neighbourhoodOfSetAsMultiset {vs : Finset V} {w : V} :
    w ∈ G.neighbourhoodOfSetAsMultiset vs ↔ w ∈ G.neighbourhoodOfSet vs := by
  rw [← Multiset.mem_toFinset, toFinset_neighbourhoodOfSetAsMultiset]

/-- The empty set has the empty multiset neighbourhood. -/
@[simp]
theorem neighbourhoodOfSetAsMultiset_empty : G.neighbourhoodOfSetAsMultiset ∅ = 0 :=
  Multiset.zero_bind _

/-- The multiset neighbourhood of a singleton is that of its vertex. -/
@[simp]
theorem neighbourhoodOfSetAsMultiset_singleton (v : V) :
    G.neighbourhoodOfSetAsMultiset {v} = G.neighbourhoodAsMultiset v :=
  Multiset.singleton_bind _ _

/-- The multiset neighbourhood of a union of disjoint sets is the sum of their multiset
neighbourhoods. -/
theorem neighbourhoodOfSetAsMultiset_union {vs ws : Finset V} (h : Disjoint vs ws) :
    G.neighbourhoodOfSetAsMultiset (vs ∪ ws) =
      G.neighbourhoodOfSetAsMultiset vs + G.neighbourhoodOfSetAsMultiset ws := by
  rw [neighbourhoodOfSetAsMultiset, ← Finset.disjUnion_eq_union _ _ h, Finset.disjUnion_val,
    Multiset.add_bind, neighbourhoodOfSetAsMultiset, neighbourhoodOfSetAsMultiset]

/-- A vertex set has at most as many distinct neighbours as outgoing edges. -/
theorem card_neighbourhoodOfSet_le (vs : Finset V) :
    #(G.neighbourhoodOfSet vs) ≤ ∑ v ∈ vs, G.outDegree v :=
  card_biUnion_le.trans (sum_le_sum fun v _ => card_neighbourhood_le_outDegree v)

/-- The cut of `S` as a filter of the edges. -/
theorem cut_eq_filter (S : Finset V) :
    G.cut S = ({e | (G.edgeMap e).fst ∈ S ∧ (G.edgeMap e).snd ∈ G.vertices \ S} : Finset _) :=
  (rfl)

/-- The cut of `S` consists of the edges that start in `S` and end at a vertex outside `S`. -/
@[simp]
theorem mem_cut {S : Finset V} {e : G.edges} :
    e ∈ G.cut S ↔ (G.edgeMap e).fst ∈ S ∧ (G.edgeMap e).snd ∈ G.vertices \ S := by
  rw [cut_eq_filter, mem_filter_univ]

/-- `eST S T` counts the edges with first endpoint in `S` and second endpoint in `T`. -/
theorem eST_eq_card_filter (S T : Finset V) :
    G.eST S T = #{e | (G.edgeMap e).fst ∈ S ∧ (G.edgeMap e).snd ∈ T} := (rfl)

/-- The size of the cut of `S` is the number of edges from `S` to the vertices outside `S`. -/
theorem card_cut (S : Finset V) : #(G.cut S) = G.eST S (G.vertices \ S) := by
  rw [cut_eq_filter, eST_eq_card_filter]

end Neighbourhood

/-! ### Adjacency and random-walk matrices -/

section Matrix

variable [DecidableEq V]

/-- The adjacency matrix of a multidigraph: the entry at `(u, v)` is the number of edges from
`u` to `v`. -/
def adjacencyMatrix : Matrix V V ℕ :=
  Matrix.of (fun u v => #{e | (G.edgeMap e).fst = u ∧ (G.edgeMap e).snd = v})

variable {G}

/-- The entry of the adjacency matrix at `(u, v)` counts the edges from `u` to `v`. -/
theorem adjacencyMatrix_apply (u v : V) :
    G.adjacencyMatrix u v = #{e | (G.edgeMap e).fst = u ∧ (G.edgeMap e).snd = v} :=
  (rfl)

/-- The multiplicity of `w` in the multiset neighbourhood of `v` is the number of edges from `v`
to `w`. -/
@[simp]
theorem count_neighbourhoodAsMultiset (v w : V) :
    (G.neighbourhoodAsMultiset v).count w = G.adjacencyMatrix v w := by
  rw [neighbourhoodAsMultiset, Multiset.count_map, ← filter_val, card_val, incidentOutEdges,
    filter_filter, adjacencyMatrix_apply]
  simp only [eq_comm]

/-- The multiplicity of `w` in the multiset neighbourhood of a vertex set is the number of edges
from the set to `w`. -/
@[simp]
theorem count_neighbourhoodOfSetAsMultiset (vs : Finset V) (w : V) :
    (G.neighbourhoodOfSetAsMultiset vs).count w = ∑ v ∈ vs, G.adjacencyMatrix v w := by
  rw [neighbourhoodOfSetAsMultiset, Multiset.count_bind, Finset.sum_eq_multiset_sum]
  simp only [count_neighbourhoodAsMultiset]

/-- The number of edges between two vertex sets is the sum of the adjacency counts. -/
theorem eST_eq_sum_adjacencyMatrix (S T : Finset V) :
    G.eST S T = ∑ u ∈ S, ∑ v ∈ T, G.adjacencyMatrix u v := by
  simp only [eST_eq_card_filter, adjacencyMatrix_apply, card_filter]
  rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp [ite_and]

/-- The adjacency matrix vanishes on the rows of the non-vertices. -/
theorem adjacencyMatrix_eq_zero_of_notMem_left {u : V} (hu : u ∉ G.vertices) (v : V) :
    G.adjacencyMatrix u v = 0 := by
  rw [adjacencyMatrix_apply, card_eq_zero, filter_eq_empty_iff]
  rintro e - ⟨rfl, -⟩
  exact hu (mem_product.1 (G.edgesValid e)).1

/-- The adjacency matrix vanishes on the columns of the non-vertices. -/
theorem adjacencyMatrix_eq_zero_of_notMem_right (u : V) {v : V} (hv : v ∉ G.vertices) :
    G.adjacencyMatrix u v = 0 := by
  rw [adjacencyMatrix_apply, card_eq_zero, filter_eq_empty_iff]
  rintro e - ⟨-, rfl⟩
  exact hv (mem_product.1 (G.edgesValid e)).2

variable [Fintype V]

/-- The row sums of the adjacency matrix are the out-degrees. -/
@[simp]
theorem sum_adjacencyMatrix_row (u : V) : ∑ v, G.adjacencyMatrix u v = G.outDegree u := by
  rw [outDegree_def, card_eq_sum_card_fiberwise (f := fun e => (G.edgeMap e).snd)
    (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun v _ => ?_
  rw [adjacencyMatrix_apply, incidentOutEdges, filter_filter]

/-- The column sums of the adjacency matrix are the in-degrees. -/
@[simp]
theorem sum_adjacencyMatrix_col (v : V) : ∑ u, G.adjacencyMatrix u v = G.inDegree v := by
  rw [inDegree_def, card_eq_sum_card_fiberwise (f := fun e => (G.edgeMap e).fst)
    (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun u _ => ?_
  rw [adjacencyMatrix_apply, incidentInEdges, filter_filter]
  simp only [and_comm]

/-- Regularity of degree `r` means that the rows and the columns of the adjacency matrix at the
vertices all sum to `r`. -/
theorem isRegularOfDegree_iff_sum_adjacencyMatrix {r : ℕ} :
    G.IsRegularOfDegree r ↔
      ∀ v ∈ G.vertices, ∑ w, G.adjacencyMatrix v w = r ∧ ∑ u, G.adjacencyMatrix u v = r := by
  simp only [isRegularOfDegree_iff, sum_adjacencyMatrix_row, sum_adjacencyMatrix_col]

variable (G) in
/-- The random walk matrix of a multidigraph: each row of the adjacency matrix divided by its
sum, the out-degree; a row of zeros is replaced by the corresponding row of the identity matrix,
so that the result is a stochastic matrix. -/
noncomputable def randomWalkMatrix : Matrix V V ℝ :=
  Matrix.of fun u v => if (∑ v, G.adjacencyMatrix u v : ℝ) = 0 then (if u = v then (1: ℝ) else
    (0: ℝ)) else (G.adjacencyMatrix u v : ℝ) / (∑ v, G.adjacencyMatrix u v : ℝ)

/-- The entries of the random walk matrix in terms of the out-degree. -/
theorem randomWalkMatrix_apply (u v : V) :
    G.randomWalkMatrix u v = if (G.outDegree u : ℝ) = 0 then (if u = v then 1 else 0)
      else (G.adjacencyMatrix u v : ℝ) / G.outDegree u := by
  simp only [randomWalkMatrix, Matrix.of_apply, ← Nat.cast_sum, sum_adjacencyMatrix_row]

/-- The rows of the random walk matrix at vertices of out-degree `0` are rows of the identity
matrix. -/
theorem randomWalkMatrix_apply_of_outDegree_eq_zero {u : V} (hu : G.outDegree u = 0) (v : V) :
    G.randomWalkMatrix u v = if u = v then 1 else 0 := by
  rw [randomWalkMatrix_apply, hu, Nat.cast_zero, ite_eq_left rfl]

/-- The random walk matrix is row stochastic. -/
theorem randomWalkMatrix_mem_rowStochastic : G.randomWalkMatrix ∈ Matrix.rowStochastic ℝ V := by
  refine Matrix.mem_rowStochastic_iff_sum.2 ⟨fun u v => ?_, fun u => ?_⟩
  · rw [randomWalkMatrix_apply]
    split_ifs <;> positivity
  · by_cases hu : G.outDegree u = 0
    · simp only [randomWalkMatrix_apply_of_outDegree_eq_zero hu, sum_ite_eq, mem_univ, ite_true]
    · have hu' : (G.outDegree u : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hu
      simp only [randomWalkMatrix_apply, ite_eq_right hu', ← sum_div, ← Nat.cast_sum,
        sum_adjacencyMatrix_row, div_self hu']

/-- For a multidigraph regular of degree `r ≠ 0`, the row of the random-walk matrix at a vertex
is the row of the adjacency matrix divided by `r`. -/
theorem randomWalkMatrix_apply_of_isRegularOfDegree {r : ℕ} (hG : G.IsRegularOfDegree r)
    (hr : r ≠ 0) {u : V} (hu : u ∈ G.vertices) (v : V) :
    G.randomWalkMatrix u v = G.adjacencyMatrix u v / r := by
  rw [randomWalkMatrix_apply, (hG u hu).1, ite_eq_right (Nat.cast_ne_zero.2 hr)]

/-- The random walk matrix of a regular multidigraph is column stochastic. -/
theorem randomWalkMatrix_mem_colStochastic (hG : G.IsRegular) :
    G.randomWalkMatrix ∈ Matrix.colStochastic ℝ V := by
  obtain ⟨r, hG⟩ := hG
  refine Matrix.mem_colStochastic_iff_sum.2
    ⟨(Matrix.mem_rowStochastic_iff_sum.1 randomWalkMatrix_mem_rowStochastic).1, fun v => ?_⟩
  have hout (u : V) (hu : u ∉ G.vertices ∨ r = 0) : G.outDegree u = 0 := by
    rcases hu with hu | hr
    · exact outDegree_eq_zero_of_notMem hu
    · by_cases hu : u ∈ G.vertices
      · rw [(hG u hu).1, hr]
      · exact outDegree_eq_zero_of_notMem hu
  by_cases hv : v ∈ G.vertices ∧ r ≠ 0
  · have hP (u : V) : G.randomWalkMatrix u v = G.adjacencyMatrix u v / r := by
      by_cases hu : u ∈ G.vertices
      · exact randomWalkMatrix_apply_of_isRegularOfDegree hG hv.2 hu v
      · rw [randomWalkMatrix_apply_of_outDegree_eq_zero (hout u (Or.inl hu)),
          adjacencyMatrix_eq_zero_of_notMem_left hu,
          ite_eq_right (ne_of_mem_of_not_mem hv.1 hu).symm,
          Nat.cast_zero, zero_div]
    simp only [hP, ← sum_div, ← Nat.cast_sum, sum_adjacencyMatrix_col, (hG v hv.1).2,
      div_self ((Nat.cast_ne_zero (R := ℝ)).2 hv.2)]
  · have hP (u : V) : G.randomWalkMatrix u v = if u = v then 1 else 0 := by
      by_cases hu : G.outDegree u = 0
      · exact randomWalkMatrix_apply_of_outDegree_eq_zero hu v
      · have hv' : v ∉ G.vertices := fun hv' => hu (hout u (Or.inr (by tauto)))
        rw [randomWalkMatrix_apply, ite_eq_right (Nat.cast_ne_zero.2 hu),
          adjacencyMatrix_eq_zero_of_notMem_right u hv', Nat.cast_zero, zero_div, ite_eq_right]
        rintro rfl
        exact hu (outDegree_eq_zero_of_notMem hv')
    simp only [hP, sum_ite_eq', mem_univ, ite_true]

end Matrix

end MultiDiGraph

end TauCeti

/-! ### Simple graphs as multidigraphs -/

namespace SimpleGraph

open Finset TauCeti

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A simple graph as a symmetric multidigraph: one arc per dart. -/
def toMultiDiGraph : MultiDiGraph V G.Dart where
  vertices := univ
  edges := univ
  edgeMap d := (d.val.fst, d.val.snd)
  edgesValid _ := by simp

/-- Every vertex of a simple graph is a vertex of its multidigraph. -/
@[simp]
theorem toMultiDiGraph_vertices : G.toMultiDiGraph.vertices = univ := (rfl)

/-- The edges of the multidigraph of a simple graph are all its darts. -/
@[simp]
theorem toMultiDiGraph_edges : G.toMultiDiGraph.edges = univ := (rfl)

/-- A dart is an edge from its first to its second vertex. -/
@[simp]
theorem toMultiDiGraph_edgeMap (d : G.toMultiDiGraph.edges) :
    G.toMultiDiGraph.edgeMap d = (d.val.fst, d.val.snd) := (rfl)

/-- Counting edges of the multidigraph of a simple graph is counting darts. -/
private theorem card_filter_toMultiDiGraph_edges (p : G.Dart → Prop) [DecidablePred p] :
    #{d : G.toMultiDiGraph.edges | p d} = #{d : G.Dart | p d} :=
  card_nbij' Subtype.val (fun d ↦ ⟨d, by simp⟩) (fun _ h ↦ by simpa using h)
    (fun _ h ↦ by simpa using h) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

variable [DecidableEq V]

/-- The adjacency matrix of the multidigraph of a simple graph is its adjacency matrix. -/
@[simp]
theorem toMultiDiGraph_adjacencyMatrix :
    G.toMultiDiGraph.adjacencyMatrix = G.adjMatrix ℕ := by
  ext u v
  simp only [MultiDiGraph.adjacencyMatrix_apply, toMultiDiGraph_edgeMap, adjMatrix_apply]
  rw [G.card_filter_toMultiDiGraph_edges fun d ↦ d.fst = u ∧ d.snd = v]
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨⟨(u, v), h⟩, eq_singleton_iff_unique_mem.2 ⟨by simp, fun d hd ↦ ?_⟩⟩
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hd
    exact (Dart.ext_iff _ _).2 (Prod.ext h1 h2)
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun d _ hd ↦ h (hd.1 ▸ hd.2 ▸ d.adj)

/-- Passing to the multidigraph preserves the neighbours of each vertex. -/
@[simp]
theorem toMultiDiGraph_neighbourhood (v : V) :
    G.toMultiDiGraph.neighbourhood v = G.neighborFinset v := by
  ext w
  rw [MultiDiGraph.mem_neighbourhood, mem_neighborFinset]
  constructor
  · rintro ⟨d, hd⟩
    rw [toMultiDiGraph_edgeMap, Prod.mk.injEq] at hd
    exact hd.1 ▸ hd.2 ▸ d.val.adj
  · exact fun h => ⟨⟨⟨(v, w), h⟩, by simp⟩, rfl⟩

/-- The out-degrees of the multidigraph of a simple graph are its degrees. -/
@[simp]
theorem toMultiDiGraph_outDegree (v : V) : G.toMultiDiGraph.outDegree v = G.degree v := by
  simp only [MultiDiGraph.outDegree_def, MultiDiGraph.incidentOutEdges, toMultiDiGraph_edgeMap]
  rw [G.card_filter_toMultiDiGraph_edges fun d ↦ d.fst = v]
  exact G.dart_fst_fiber_card_eq_degree v

/-- The in-degrees of the multidigraph of a simple graph are its degrees. -/
@[simp]
theorem toMultiDiGraph_inDegree (v : V) : G.toMultiDiGraph.inDegree v = G.degree v := by
  simp only [MultiDiGraph.inDegree_def, MultiDiGraph.incidentInEdges, toMultiDiGraph_edgeMap]
  rw [G.card_filter_toMultiDiGraph_edges fun d ↦ d.snd = v, ← G.dart_fst_fiber_card_eq_degree v]
  exact card_nbij' Dart.symm Dart.symm (fun _ h ↦ by simpa using h) (fun _ h ↦ by simpa using h)
    (fun d _ ↦ d.symm_symm) fun d _ ↦ d.symm_symm

/-- The multidigraph of a `d`-regular simple graph is regular of degree `d`. -/
theorem toMultiDiGraph_isRegularOfDegree (d : ℕ) (h : G.IsRegularOfDegree d) :
    G.toMultiDiGraph.IsRegularOfDegree d := fun v _ =>
  ⟨(G.toMultiDiGraph_outDegree v).trans (h.degree_eq v),
    (G.toMultiDiGraph_inDegree v).trans (h.degree_eq v)⟩

end SimpleGraph

namespace TauCeti.MultiDiGraph

open Finset

/-! ### Vertex expansion -/

section Expansion

variable {V E : Type*} [DecidableEq V]

/-- A multidigraph is a `(K, A)` vertex expander if every set `s` of at most `K` vertices has at
least `A * #s` (outgoing) neighbours. -/
def IsVertexExpander (G : MultiDiGraph V E) (K A : ℝ) : Prop :=
  ∀ s : Finset V, s ⊆ G.vertices →
       (A * #s ≤ #(G.neighbourhoodOfSet s)) ∨ K < #s

/-- A multidigraph is bipartite with left part `vleft` if `vleft` is a set of vertices and no
edge joins two vertices both in `vleft` or both outside it. -/
def IsBipartiteWithLeft (G : MultiDiGraph V E) (vleft : Finset V) : Prop :=
  vleft ⊆ G.vertices
  ∧ (∀ u ∈ vleft, ∀ v ∈ vleft,
  ¬ (∃ e, (G.edgeMap e).fst = u ∧ (G.edgeMap e).snd = v ))
  ∧ (∀ u ∉ vleft, ∀ v ∉ vleft,
  ¬ (∃ e, (G.edgeMap e).fst = u ∧ (G.edgeMap e).snd = v ))

/-- A multidigraph is in the class `Bip(n, r)` with left part `vleft`: it is bipartite with left
part `vleft` of `n` vertices out of `2 n`, and every left vertex has out-degree `r`. -/
def IsBalancedLeftRegularBipartite (G : MultiDiGraph V E) (n : ℕ) (r : ℕ)
    (vleft : Finset V) : Prop :=
  #vleft = n
  ∧ #G.vertices = 2 * n
  ∧ G.IsBipartiteWithLeft vleft
  ∧ ∀ u ∈ vleft, G.outDegree u = r

/-- A multidigraph is a `(K, A)` bipartite vertex expander with left part `vleft` if it lies in
some `Bip(n, r)` with that left part and every set `s` of at most `K` left vertices has at least
`A * #s` neighbours. -/
def IsBipartiteVertexExpander (G : MultiDiGraph V E) (K : ℝ) (A : ℝ) (vleft : Finset V) : Prop :=
  ∃ n : ℕ, ∃ r : ℕ, (G.IsBalancedLeftRegularBipartite n r vleft) ∧
      ∀ s ⊆ vleft, (A * #s ≤ #(G.neighbourhoodOfSet s)) ∨ K < #s

variable {G : MultiDiGraph V E}

/-- A `(K, A)` vertex expander: every set `s` of at most `K` vertices has at least `A * #s`
neighbours. -/
theorem isVertexExpander_iff {K A : ℝ} :
    G.IsVertexExpander K A ↔ ∀ s ⊆ G.vertices, #s ≤ K → A * #s ≤ #(G.neighbourhoodOfSet s) := by
  simp only [IsVertexExpander, or_iff_not_imp_right, not_lt]

/-- Vertex expansion is preserved when the size bound `K` and the expansion factor `A`
decrease. -/
theorem IsVertexExpander.mono {K K' A A' : ℝ} (h : G.IsVertexExpander K A) (hK : K' ≤ K)
    (hA : A' ≤ A) : G.IsVertexExpander K' A' := fun s hs =>
  (h s hs).imp (le_trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) hK.trans_lt

omit [DecidableEq V] in
/-- Unfolding `IsBipartiteWithLeft`. -/
theorem isBipartiteWithLeft_iff {vleft : Finset V} :
    G.IsBipartiteWithLeft vleft ↔ vleft ⊆ G.vertices ∧
      (∀ u ∈ vleft, ∀ v ∈ vleft, ¬ ∃ e, (G.edgeMap e).fst = u ∧ (G.edgeMap e).snd = v) ∧
      ∀ u ∉ vleft, ∀ v ∉ vleft, ¬ ∃ e, (G.edgeMap e).fst = u ∧ (G.edgeMap e).snd = v :=
  Iff.rfl

/-- Unfolding `IsBalancedLeftRegularBipartite`. -/
theorem isBalancedLeftRegularBipartite_iff {n r : ℕ} {vleft : Finset V} :
    G.IsBalancedLeftRegularBipartite n r vleft ↔ #vleft = n ∧ #G.vertices = 2 * n ∧
      G.IsBipartiteWithLeft vleft ∧ ∀ u ∈ vleft, G.outDegree u = r :=
  Iff.rfl

/-- Unfolding `IsBipartiteVertexExpander`. -/
theorem isBipartiteVertexExpander_iff {K A : ℝ} {vleft : Finset V} :
    G.IsBipartiteVertexExpander K A vleft ↔
      ∃ n r : ℕ, G.IsBalancedLeftRegularBipartite n r vleft ∧
      ∀ s ⊆ vleft, A * #s ≤ #(G.neighbourhoodOfSet s) ∨ K < #s :=
  Iff.rfl

/-- Bipartite vertex expansion is preserved when the size bound `K` and the expansion factor `A`
decrease. -/
theorem IsBipartiteVertexExpander.mono {K K' A A' : ℝ} {vleft : Finset V}
    (h : G.IsBipartiteVertexExpander K A vleft) (hK : K' ≤ K) (hA : A' ≤ A) :
    G.IsBipartiteVertexExpander K' A' vleft := by
  obtain ⟨n, r, hb, hs⟩ := h
  exact ⟨n, r, hb, fun s hsv => (hs s hsv).imp
    (le_trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) hK.trans_lt⟩

end Expansion

end TauCeti.MultiDiGraph
