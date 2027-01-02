/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Dist
import TauCeti.Combinatorics.SimpleGraph.Paths
import TauCeti.Combinatorics.SimpleGraph.WalkFrom

/-!
# A finite tree of maximum degree two is a path graph

A finite connected graph in which every vertex has at most two neighbours is a path or a cycle, and
acyclicity leaves the path. This file proves that identification in the form a consumer wants: a
finite tree of maximum degree two is isomorphic to Mathlib's `SimpleGraph.pathGraph` on as many
vertices as it has, so its vertices can be numbered `0, …, n - 1` with two of them adjacent exactly
when their numbers are consecutive.

The proof takes a path `p` of greatest length in the graph, which Mathlib's
`SimpleGraph.exists_isPath_forall_isPath_length_le_length` supplies. Every neighbour of a vertex of
`p` again lies on `p`: at an interior vertex because the two neighbours along `p` already exhaust
the degree bound, and at an endpoint because a neighbour off `p` could be prepended, contradicting
maximality. The vertices of `p` therefore admit no boundary edge, so connectedness makes them all of
the vertices, and a count of edges finishes the argument: a tree has one edge fewer than it has
vertices, `p` already supplies that many distinct edges, and so every edge of the graph is an edge
of `p`. The subgraph spanned by `p` is therefore all of `G`, and Mathlib's
`SimpleGraph.Walk.IsPath.pathGraphIsoToSubgraph` identifies it with a path graph.

## Main results

* `SimpleGraph.pathGraph_add_one_adj_iff`: the vertices adjacent to `k` in `pathGraph (m + 1)` are
  `k + 1`, unless `k` is the last vertex, and `k - 1`, unless `k = 0`.
* `SimpleGraph.neighborFinset_pathGraph`, `SimpleGraph.prod_neighborFinset_pathGraph`,
  `SimpleGraph.sum_neighborFinset_pathGraph`, `SimpleGraph.degree_pathGraph`: the neighbour finset
  of a vertex of `pathGraph n`, products or sums over it, and its degree.
* `SimpleGraph.degree_pathGraph_last`: the last vertex of `pathGraph (n + 2)` has degree `1`.
* `SimpleGraph.dist_pathGraph`: graph distance is the absolute difference of the vertex labels.
* `SimpleGraph.Walk.mem_support_of_le_pathGraph`: a walk in a subgraph of a path graph visits every
  vertex between its ends.
* `SimpleGraph.edgeFinset_pathGraph_add_one`, `SimpleGraph.prod_edgeFinset_pathGraph_add_one`,
  `SimpleGraph.sum_edgeFinset_pathGraph_add_one`: the edges of `pathGraph (m + 1)` as an image of
  `Fin m`, and products or sums over them.
* `SimpleGraph.reachable_induce_pathGraph`: two vertices of an induced subgraph of a path graph
  are reachable when the whole interval between them lies in the vertex set.
* `SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two`: a finite tree of maximum degree two
  is isomorphic to the path graph on its vertices.
* `SimpleGraph.Iso.adj_iff_of_pathGraph`: adjacency read through such a numbering is
  consecutiveness of the numbers.
* `TauCeti.pathGraphRevIso`: the reversal automorphism of a path graph, which reverses a numbering.

## References

The argument is the standard one; see R. Diestel, *Graph Theory*, 5th ed., Ch. 1.5, for trees and
their edge count.
-/

public section

namespace TauCeti

open SimpleGraph

/-! ## Reversing a path graph -/

/-- **Reversal is an automorphism of a path graph.** Composing with it reverses a numbering of a
graph as a path. The body is exported unexposed, so `pathGraphRevIso_apply` is the interface an
importing module computes with. -/
def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro i j
    simp only [pathGraph_adj, Fin.revPerm_apply, Fin.val_rev]
    omega

@[simp] theorem pathGraphRevIso_apply {n : ℕ} (i : Fin n) : pathGraphRevIso n i = i.rev := (rfl)

end TauCeti

namespace SimpleGraph

/-! ## Neighbours in a path graph -/

/-- **Adjacency in a path graph, by successor and predecessor**: the neighbours of a vertex `k` of
`pathGraph (m + 1)` are `k + 1`, unless `k` is the last vertex, and `k - 1`, unless `k = 0`. The
sum and the difference are taken in `Fin (m + 1)`, where they wrap around at the excluded ends. -/
theorem pathGraph_add_one_adj_iff {m : ℕ} {k y : Fin (m + 1)} :
    (pathGraph (m + 1)).Adj k y ↔ (k ≠ Fin.last m ∧ k + 1 = y) ∨ (k ≠ 0 ∧ k - 1 = y) := by
  rw [pathGraph_adj]
  refine or_congr ?_ ?_
  · rcases eq_or_ne k (Fin.last m) with h | h
    · simp only [h, ne_eq, not_true, false_and, iff_false, Fin.val_last]
      omega
    · rw [and_iff_right h, Fin.ext_iff, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)]
  · rcases eq_or_ne k 0 with h | h
    · simp [h]
    · have := Fin.val_ne_zero_iff.2 h
      rw [and_iff_right h, Fin.ext_iff, Fin.val_sub_one_of_ne_zero h]
      omega

/-- **Neighbours of a vertex in a path graph**: `v` is joined to `v - 1` when `0 < v` and to
`v + 1` when `v + 1 < n`. -/
theorem neighborFinset_pathGraph {n : ℕ} (v : Fin n) [Fintype ((pathGraph n).neighborSet v)] :
    (pathGraph n).neighborFinset v =
      (if h : 0 < (v : ℕ) then {⟨(v : ℕ) - 1, by omega⟩} else ∅) ∪
        (if h : (v : ℕ) + 1 < n then {⟨(v : ℕ) + 1, h⟩} else ∅) := by
  ext u
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union]
  split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- **Product over the neighbours of a vertex in a path graph**: the product over the neighbours of
`v` in `pathGraph n` splits into the predecessor factor (when `0 < v`) and the successor factor
(when `v + 1 < n`). -/
@[to_additive /-- **Sum over the neighbours of a vertex in a path graph**: the sum over the
neighbours of `v` in `pathGraph n` splits into the predecessor term (when `0 < v`) and the
successor term (when `v + 1 < n`). -/]
theorem prod_neighborFinset_pathGraph {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M)
    (v : Fin n) [Fintype ((pathGraph n).neighborSet v)] :
    ∏ u ∈ (pathGraph n).neighborFinset v, f u =
      (if h : 0 < (v : ℕ) then f ⟨(v : ℕ) - 1, by omega⟩ else 1) *
        (if h : (v : ℕ) + 1 < n then f ⟨(v : ℕ) + 1, h⟩ else 1) := by
  rw [neighborFinset_pathGraph, Finset.prod_union]
  · congr 1 <;> split_ifs <;> simp
  · split_ifs <;> simp [Fin.ext_iff]

/-- **Degree of a vertex in a path graph**: one for the predecessor (when `0 < v`) plus one for
the successor (when `v + 1 < n`). -/
theorem degree_pathGraph {n : ℕ} (v : Fin n) [Fintype ((pathGraph n).neighborSet v)] :
    (pathGraph n).degree v =
      (if 0 < (v : ℕ) then 1 else 0) + (if (v : ℕ) + 1 < n then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, sum_neighborFinset_pathGraph]
  split_ifs <;> rfl

/-- The last vertex of the path on `n + 2` vertices has degree `1`. -/
theorem degree_pathGraph_last (n : ℕ)
    [Fintype ((pathGraph (n + 2)).neighborSet (Fin.last (n + 1)))] :
    (pathGraph (n + 2)).degree (Fin.last (n + 1)) = 1 := by
  rw [degree_pathGraph]
  simp

/-! ## Distance in a path graph -/

/-- The distance between two vertices of a path graph is the absolute difference of their
labels. -/
@[simp]
theorem dist_pathGraph {n : ℕ} (i j : Fin n) : (pathGraph n).dist i j = Nat.dist i j := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, Nat.dist_comm]
    exact this j i (le_of_not_ge hij)
  rw [Nat.dist_eq_sub_of_le hij]
  apply le_antisymm
  · -- The consecutive labels from i to j give a walk of the required length.
    let s : Fin (j.val - i.val + 1) → Fin n := fun k ↦ ⟨i.val + k.val, by omega⟩
    have hs : (pathGraph n).IsWalkFrom i s := by
      refine (isWalkFrom_iff _).2 ⟨Fin.ext (by simp [s]), fun k ↦ ?_⟩
      exact pathGraph_adj.mpr (Or.inl (by simp [s, Nat.add_assoc]))
    obtain ⟨p, hp, -⟩ := hs.exists_walk
    have hlast : s (Fin.last _) = j := Fin.ext (Nat.add_sub_of_le hij)
    simpa only [hlast, hp] using dist_le p
  · -- No walk increases the label by more than one per step.
    obtain ⟨p, hp⟩ := (preconnected_pathGraph n i j).exists_walk_length_eq_dist
    have hs : (pathGraph n).IsWalkFrom i (fun k : Fin (p.length + 1) ↦ p.getVert k) :=
      (isWalkFrom_iff _).2 ⟨by simp, fun k ↦ p.adj_getVert_succ k.isLt⟩
    rw [Nat.sub_le_iff_le_add', ← hp]
    simpa using hs.le_add_nsmul_of_adj_le_add Fin.val 1
      (fun u v huv ↦ by have := pathGraph_adj.mp huv; omega) (Fin.last _)

/-! ## Walks in a path graph -/

/-- **A walk in a subgraph of a path graph visits every vertex between its ends.** -/
theorem Walk.mem_support_of_le_pathGraph {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    (p : G.Walk i j) (hG : G ≤ pathGraph n) {x : Fin n} (hix : i ≤ x) (hxj : x ≤ j) :
    x ∈ p.support := by
  -- `pathGraph n` is by definition the Hasse diagram of `Fin n`.
  have hle : G ≤ hasse (Fin n) := hG
  rw [← p.support_mapLe_eq_support hle]
  exact (p.mapLe hle).mem_support_hasse_of_ge_of_le hix hxj

/-! ## Edges of a path graph -/

/-- **Edges of a path graph**: the edges of `pathGraph (m + 1)` are the pairs of consecutive
vertices `k` and `k + 1`, for `k : Fin m`. -/
theorem edgeFinset_pathGraph_add_one (m : ℕ) [Fintype (pathGraph (m + 1)).edgeSet] :
    (pathGraph (m + 1)).edgeFinset = Finset.univ.image fun k : Fin m ↦ s(k.castSucc, k.succ) := by
  ext e
  induction e using Sym2.ind with | _ x y => ?_
  simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_image, Finset.mem_univ,
    true_and, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  refine ⟨fun h ↦ ?_, by grind⟩
  rcases h with h | h
  · exact ⟨⟨x, by omega⟩, .inl ⟨rfl, h⟩⟩
  · exact ⟨⟨y, by omega⟩, .inr ⟨rfl, h⟩⟩

/-- **Product over the edges of a path graph**: a product over the edges of `pathGraph (m + 1)` is
the product over `k : Fin m` of the factors at the edges joining `k` and `k + 1`. -/
@[to_additive sum_edgeFinset_pathGraph_add_one
/-- **Sum over the edges of a path graph**: a sum over the edges of `pathGraph (m + 1)` is the sum
over `k : Fin m` of the terms at the edges joining `k` and `k + 1`. -/]
theorem prod_edgeFinset_pathGraph_add_one {M : Type*} [CommMonoid M] {m : ℕ}
    [Fintype (pathGraph (m + 1)).edgeSet] (f : Sym2 (Fin (m + 1)) → M) :
    ∏ e ∈ (pathGraph (m + 1)).edgeFinset, f e = ∏ k : Fin m, f s(k.castSucc, k.succ) := by
  rw [edgeFinset_pathGraph_add_one, Finset.prod_image]
  intro k _ l _ h
  simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  omega

/-! ## Reachability in induced subgraphs of a path graph -/

/-- Walking right along the path from `a` to `m` stays inside an induced subgraph when every
intermediate vertex lies in its vertex set. -/
private lemma reachable_induce_pathGraph_of_le {n : ℕ} {D : Set (Fin n)} {a : Fin n}
    (ha : a ∈ D) :
    ∀ (m : ℕ) (ham : (a : ℕ) ≤ m) (hm : m < n)
      (hseg : ∀ k : ℕ, (a : ℕ) ≤ k → k ≤ m → ∀ hk : k < n, (⟨k, hk⟩ : Fin n) ∈ D),
      ((pathGraph n).induce D).Reachable ⟨a, ha⟩ ⟨⟨m, hm⟩, hseg m ham le_rfl hm⟩ := by
  intro m ham
  induction m, ham using Nat.le_induction with
  | base =>
    intro hm hseg
    exact ⟨Walk.nil⟩
  | succ m ham ih =>
    intro hm hseg
    have hm' : m < n := by omega
    have hstep := ih hm' (fun k hk1 hk2 hk ↦ hseg k hk1 (by omega) hk)
    have hadj : ((pathGraph n).induce D).Adj
        ⟨⟨m, hm'⟩, hseg m ham (Nat.le_succ m) hm'⟩
        ⟨⟨m + 1, hm⟩, hseg (m + 1) (ham.trans (Nat.le_succ m)) le_rfl hm⟩ := by
      rw [induce_adj, pathGraph_adj]
      exact Or.inl (by simp)
    exact hstep.trans hadj.reachable

/-- **Reachability in an induced subgraph of a path graph**: if the whole interval between two
vertices `a` and `b` of `pathGraph n` lies in `D`, then `a` and `b` are reachable in the induced
subgraph on `D`, by walking along the path. -/
theorem reachable_induce_pathGraph {n : ℕ} {D : Set (Fin n)} {a b : Fin n}
    (ha : a ∈ D) (hb : b ∈ D) (hseg : Set.uIcc a b ⊆ D) :
    ((pathGraph n).induce D).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨m, hm⟩ := b
  rcases le_total (a : ℕ) m with hab | hab
  · exact reachable_induce_pathGraph_of_le ha m hab hm
      (fun k hk1 hk2 hk => hseg (Set.mem_uIcc.2 (Or.inl ⟨hk1, hk2⟩)))
  · exact (reachable_induce_pathGraph_of_le hb (a : ℕ) hab a.isLt
      (fun k hk1 hk2 hk => hseg (Set.mem_uIcc.2 (Or.inr ⟨hk1, hk2⟩)))).symm

/-- **An order-connected induced subgraph of a path graph is connected**: a nonempty
`OrdConnected` set of vertices of `pathGraph n` induces a connected subgraph, since
the whole interval between any two of its vertices lies in the set. -/
theorem connected_induce_pathGraph_of_ordConnected {n : ℕ} {D : Set (Fin n)}
    (hD : D.OrdConnected) (hne : D.Nonempty) :
    ((pathGraph n).induce D).Connected := by
  obtain ⟨a, ha⟩ := hne
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨a, ha⟩, fun ⟨y, hy⟩ => reachable_induce_pathGraph ha hy ?_⟩
  intro z hz
  rw [Set.mem_uIcc] at hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hD.out ha hy ⟨h1, h2⟩
  · exact hD.out hy ha ⟨h1, h2⟩

variable {V : Type*} {G : SimpleGraph V}

/-! ## Numbering a graph as a path -/

/-- **Adjacency read through a numbering of a graph as a path**: two vertices are adjacent exactly
when their numbers are consecutive. -/
theorem Iso.adj_iff_of_pathGraph {n : ℕ} (f : G ≃g pathGraph n) (i j : V) :
    G.Adj i j ↔ (f i : ℕ) + 1 = (f j : ℕ) ∨ (f j : ℕ) + 1 = (f i : ℕ) := by
  simpa only [pathGraph_adj] using f.map_adj_iff.symm

/-! ## A finite tree of maximum degree two -/

/-- **Every vertex of a connected graph of maximum degree two lies on a longest path.** An interior
vertex of the path already has two neighbours on it, an endpoint has all of its neighbours on it by
maximality, so the vertices of the path admit no boundary edge and connectedness forces them to be
all of the vertices. -/
private lemma forall_mem_support_of_degree_le_two [G.LocallyFinite] (hconn : G.Connected)
    (hdeg : ∀ x, G.degree x ≤ 2) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) (x : V) :
    x ∈ p.support := by
  by_contra hx
  -- A walk from the first vertex of `p` to `x` crosses out of the vertices of `p`.
  obtain ⟨d, -, ha, hb⟩ := ((hconn.preconnected u x).some).exists_boundary_dart
    {y | y ∈ p.support} (Walk.start_mem_support p) hx
  set a := d.toProd.1
  set b := d.toProd.2
  have hab : G.Adj a b := d.adj
  obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [Walk.getVert_zero] at hi
    exact hb (hp.mem_support_of_forall_length_le_of_adj (hmax _ _) (hi ▸ hab.symm))
  rcases eq_or_lt_of_le hile with hlast | hlt
  · -- `a` is the last vertex of `p`, so `b` could be appended to the reversed path.
    rw [hlast, Walk.getVert_length] at hi
    have hbmem := hp.reverse.mem_support_of_forall_length_le_of_adj
      (by simpa only [Walk.length_reverse] using hmax _ _) (hi ▸ hab.symm)
    exact hb (by simpa using hbmem)
  -- `a` is an interior vertex: its two neighbours along `p`, together with `b`, are three.
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hpath : (p.toSubgraph.neighborSet a).ncard = 2 := by
    rw [← hi]
    exact hp.ncard_neighborSet_toSubgraph_internal_eq_two (by omega) (by omega)
  have hbnot : b ∉ p.toSubgraph.neighborSet a := fun hba ↦
    hb (p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts a hba))
  have hsub := p.toSubgraph.neighborSet_subset a
  have hle := Set.ncard_le_ncard (Set.insert_subset hab hsub)
  rw [Set.ncard_insert_of_notMem hbnot ((G.neighborSet a).toFinite.subset hsub), hpath,
    ncard_neighborSet] at hle
  have := hdeg a
  omega

/-- **A finite tree of maximum degree two is a path graph.** Its vertices can be numbered
`0, …, n - 1` so that two of them are adjacent exactly when their numbers are consecutive.

Both hypotheses are needed: a cycle graph is connected with every degree two and is not a path, and
a star with three arms is a tree that is not one. -/
theorem IsTree.nonempty_iso_pathGraph_of_degree_le_two [Fintype V] [G.LocallyFinite]
    (hG : G.IsTree) (hdeg : ∀ x, G.degree x ≤ 2) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hsupp : ∀ x : V, x ∈ p.support :=
    forall_mem_support_of_degree_le_two hG.connected hdeg hp hmax
  -- The path is spanning, so it has as many vertices as the graph.
  have hcard : p.length + 1 = Fintype.card V := by
    rw [← p.length_support, (hp.isHamiltonian_of_mem hsupp).length_support]
  -- A tree has one edge fewer than it has vertices, and the path already has that many.
  have heq : p.edges.toFinset = G.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
    · exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hp.support_nodup),
        Walk.length_edges]
      have := hG.card_edgeFinset
      omega
  -- The path spans every vertex and every edge, so the subgraph it traverses is all of `G`.
  have htop : p.toSubgraph = ⊤ := by
    ext a b
    · simpa using hsupp a
    · rw [Subgraph.top_adj]
      refine ⟨fun h ↦ h.adj_sub, fun h ↦ Walk.adj_toSubgraph_iff_mem_edges.mpr ?_⟩
      rw [← List.mem_toFinset, heq]
      exact mem_edgeFinset.mpr h
  have hiso : p.toSubgraph.coe ≃g G := by rw [htop]; exact Subgraph.topIso
  rw [← hcard]
  exact ⟨(hp.pathGraphIsoToSubgraph.trans hiso).symm⟩

end SimpleGraph
