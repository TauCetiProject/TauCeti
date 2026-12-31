/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Contract
public import TauCeti.Combinatorics.SimpleGraph.Maps
public import TauCeti.Data.List.OneDegenerateOrder
import Mathlib.GroupTheory.Perm.List
import TauCeti.Combinatorics.SimpleGraph.SpanningForest

/-!
# Paths and degrees in acyclic simple graphs

This file records consequences of acyclicity for paths and for degrees (a nonempty finite
forest has a vertex of degree at most one, so a nonempty finite regular forest has degree at
most one), deduces that the letters of a list on which a graph induces a forest can be put in a
one-degenerate order by peeling off leaves, and gives a height criterion and a counting criterion
for acyclicity: a graph with `n` vertices, `m` edges and `c` components has `n ≤ m + c`,
and a finite one is a forest exactly when equality holds. Two facts about forests give the
independence axioms of the cycle matroid of a graph: a forest with more edges than a graph with
finitely many edges has an edge joining two components of that graph, and a graph is acyclic when
its finite subgraphs are.

## Main results

* `SimpleGraph.isAcyclic_of_forall_adj_le_eq`: a graph with a height function for which every
  vertex has at most one neighbour of height at most its own is acyclic.
* `SimpleGraph.card_le_ncard_edgeSet_add_card_connectedComponent`: a graph with `n` vertices,
  `m` edges and `c` connected components has `n ≤ m + c`.
* `SimpleGraph.isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent`: a finite graph is acyclic
  exactly when `m + c = n`.
* `SimpleGraph.IsAcyclic.exists_adj_not_reachable_of_ncard_lt`: if a graph with finitely many
  edges has fewer edges than a forest, some edge of the forest joins two vertices the graph does
  not join.
* `SimpleGraph.isAcyclic_fromEdgeSet_iff_forall_finite`: the graph with edge set `I` is acyclic
  exactly when the graph with edge set `J` is, for every finite `J ⊆ I`.
* `SimpleGraph.isAcyclic_iff_induce_and_induce_compl`: a graph with no edge between `s` and its
  complement is acyclic exactly when the graphs induced on `s` and on the complement are.
* `SimpleGraph.IsAcyclic.exists_degree_le_one`: a nonempty finite forest has a vertex of degree
  at most one.
* `SimpleGraph.IsAcyclic.exists_degree_eq_one_of_ne_bot`: a locally finite forest with finitely
  many edges and at least one edge has a vertex of degree one.
* `SimpleGraph.exists_isCycle_of_forall_degree_ne_one`: a locally finite graph with finitely many
  edges, at least one edge and no vertex of degree one contains a cycle.
* `SimpleGraph.IsAcyclic.involutive_of_forall_adj`: a permutation of a finite forest that moves
  vertices only to neighbours is an involution.
* `SimpleGraph.isAcyclic_iff_forall_involutive`: conversely, a finite graph is a forest when every
  such permutation is an involution.
* `SimpleGraph.IsAcyclic.degree_le_one_of_isRegularOfDegree`: a nonempty finite regular
  forest has degree at most one.
* `List.exists_perm_isOneDegenerateOrder`: a list on which a graph induces a forest can be
  rearranged into a one-degenerate order for the graph.
* `SimpleGraph.IsAcyclic.not_adj_getVert_of_add_one_lt`: nonconsecutive vertices of a path
  in an acyclic graph are not adjacent.
* `SimpleGraph.IsAcyclic.adj_getVert_iff_succ`: two vertices of a path in an acyclic graph are
  adjacent exactly when their indices are consecutive.
* `SimpleGraph.IsAcyclic.not_adj_getVert_of_adj_start`, `…_of_adj_end`: an off-path neighbour of an
  end of a path is not adjacent to the other path vertices; `adj_getVert_iff_eq_zero`,
  `adj_getVert_iff_eq_length` restate this as an adjacency characterization.
* `SimpleGraph.IsAcyclic.not_adj_of_adj_of_adj`: an acyclic graph is triangle-free, so the ends
  of a path `a - b - c` are not adjacent.
* `SimpleGraph.isAcyclic_contract_degree_two`: contracting a vertex of degree two into one of its
  two neighbours (`SimpleGraph.contract`) preserves acyclicity.
* `SimpleGraph.IsAcyclic.ne_of_adj_start_of_adj_end`: an off-walk neighbour of a walk's start
  differs from every neighbour of its end.
* `SimpleGraph.IsAcyclic.not_adj_of_adj_start_of_adj_end`: when both lie off the walk, such a
  neighbour of the start and a neighbour of the end are not adjacent.
* `SimpleGraph.IsAcyclic.mem_support_of_dist_add_dist_eq`: in a forest, every walk from `u` to `v`
  visits the vertices of their component that lie between `u` and `v`.
* `SimpleGraph.IsAcyclic.existsUnique_adj_dist_lt`: in a forest every vertex reachable from a
  root, other than the root itself, has exactly one neighbour closer to the root.
* `SimpleGraph.IsTree.card_filter_neighborFinset_dist_lt`: in a finite tree a root has no
  neighbour closer to it, and every other vertex has exactly one.
* `SimpleGraph.IsTree.card_filter_dist_lt_add_card_filter_dist_gt`: no neighbour of a vertex of a
  tree is at its distance from a root.
* `SimpleGraph.IsAcyclic.two_mul_dist_le`: in a forest, the distance to a fixed vertex is convex
  along the paths.
* `SimpleGraph.IsAcyclic.dist_eq_add_of_adj`: a geodesic of a forest which leaves `v` away from `s`
  goes on moving away from `s`.
* `SimpleGraph.IsAcyclic.two_mul_sum_dist_lt`: the sum of the distances to all vertices is strictly
  convex along the paths of a finite forest.
* `SimpleGraph.IsAcyclic.eq_of_adj_of_sum_dist_le`: a vertex of a finite forest has at most one
  neighbour whose sum of distances to all vertices is at most its own.
* `SimpleGraph.childCount`: the number of children of a vertex in a rooted graph, that is, of
  neighbours farther from the root.
* `SimpleGraph.IsAcyclic.childCount_add_one`: in a forest, a vertex of finite degree reachable from
  the root, other than the root itself, has one more neighbour than it has children.
* `SimpleGraph.IsTree.sum_degrees_eq`: the degrees of a finite tree sum to `2 (n - 1)`.
* `SimpleGraph.IsTree.card_dart_add_one`: the oriented edges of a finite tree are one fewer than
  its vertices and edges together.
* `SimpleGraph.isTree_fin_two_iff`: the only tree on `Fin 2` is the complete graph.
* `SimpleGraph.IsTree.induce_compl_singleton_of_degree_eq_one`: deleting a leaf of a tree leaves a
  tree.
* `SimpleGraph.IsTree.spanningCoe_sup_edge`: adding a leaf `ℓ` to a tree on `{ℓ}ᶜ` gives a tree.
* `SimpleGraph.isTreeLeafEquiv`: the trees in which `ℓ` is a leaf with neighbour `u` correspond
  to the trees on `{ℓ}ᶜ`, by deleting `ℓ`.

The distance lemmas for trees are adapted from the file
`ASGT/SpanningTreesAndResistance/TreeDistance.lean` of the project lean-ASGT
(https://github.com/bjbraams/lean-ASGT).
-/

public section

namespace SimpleGraph

/-- **A height criterion for acyclicity.** If `f` is a height function on the vertices such that
every vertex has at most one neighbour whose height is at most its own, then the graph is
acyclic: on a cycle, a vertex of greatest height would have two distinct such neighbours. -/
theorem isAcyclic_of_forall_adj_le_eq {V α : Type*} [LinearOrder α]
    {G : SimpleGraph V} (f : V → α)
    (h : ∀ ⦃v u w : V⦄, G.Adj v u → G.Adj v w → f u ≤ f v → f w ≤ f v → u = w) :
    G.IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  -- Rotate the cycle so that it starts at a vertex `w` of greatest height.
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hw
  have hc' := hc.rotate hw
  have hle : ∀ i, f ((c.rotate w hw).getVert i) ≤ f w := fun i =>
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw).mp
      ((c.rotate w hw).getVert_mem_support i)))
  -- Its second and penultimate vertices are distinct neighbours of `w` of height at most `f w`.
  exact hc'.snd_ne_penultimate <| h ((c.rotate w hw).adj_snd hc'.not_nil)
    ((c.rotate w hw).adj_penultimate hc'.not_nil).symm (hle _) (hle _)

/-- A path in an acyclic graph has no chord: vertices separated by at least one intermediate
vertex cannot be adjacent. -/
theorem IsAcyclic.not_adj_getVert_of_add_one_lt {V : Type*}
    {G : SimpleGraph V} {u v : V}
    (hG : G.IsAcyclic) {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hij : i + 1 < j)
    (hj : j ≤ p.length) : ¬G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  have hij' : i ≤ j := by omega
  have hmem : p.getVert j ∈ (p.drop i).support := by
    simpa [Nat.add_sub_of_le hij'] using (p.drop i).getVert_mem_support (j - i)
  have heq := hG.eq_snd_of_adj_start (hp.drop i) hadj hmem
  have hsnd : (p.drop i).snd = p.getVert (i + 1) := by simp [Walk.snd]
  rw [hsnd] at heq
  have := hp.getVert_injOn (by omega : i + 1 ≤ p.length) hj heq.symm
  omega

/-- In a path of an acyclic graph, two vertices are adjacent exactly when their indices are
consecutive. -/
theorem IsAcyclic.adj_getVert_iff_succ {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hG : G.IsAcyclic) (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  constructor
  · intro hadj
    rcases lt_trichotomy i j with hij' | rfl | hji'
    · have : ¬i + 1 < j := fun hlt ↦ hG.not_adj_getVert_of_add_one_lt hp hlt hj hadj
      exact Or.inl (by omega)
    · exact (hadj.ne rfl).elim
    · have : ¬j + 1 < i := fun hlt ↦ hG.not_adj_getVert_of_add_one_lt hp hlt hi hadj.symm
      exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

/-- **An off-walk neighbour of a walk's start differs from every neighbour of its end.** In an
acyclic graph, for a walk with distinct endpoints. Only the start-side vertex is required to lie
off the walk; the end-side one is unconstrained. -/
theorem IsAcyclic.ne_of_adj_start_of_adj_end {V : Type*} {G : SimpleGraph V}
    {u v : V} (hG : G.IsAcyclic) (huv : u ≠ v) {q : G.Walk u v}
    {a b : V} (ha : G.Adj u a) (ha' : a ∉ q.support) (hb : G.Adj v b) : a ≠ b := by
  classical
  rintro rfl
  -- Pass to the bypass of `q`, a path whose support lies in that of `q`.
  have hp := q.bypass_isPath.cons (fun h ↦ ha' (q.support_bypass_subset_support h)) (h := ha.symm)
  -- `a = b` makes `a` adjacent to the far end `v` of the path `a — u — … — v`, so acyclicity
  -- forces `v` to be that path's second vertex, which is `u`.
  have hv := hG.eq_snd_of_adj_start hp hb.symm (Walk.end_mem_support _)
  rw [Walk.snd_cons] at hv
  exact huv hv.symm

/-- **Neighbours of a walk's two ends, both lying off the walk, are not adjacent.** In an acyclic
graph, no edge joins a vertex adjacent to the start of a walk to one adjacent to its end. Here
both are required to lie off the walk, unlike in `ne_of_adj_start_of_adj_end`. -/
theorem IsAcyclic.not_adj_of_adj_start_of_adj_end {V : Type*}
    {G : SimpleGraph V} {u v : V} (hG : G.IsAcyclic) {q : G.Walk u v}
    {a b : V} (ha : G.Adj u a) (ha' : a ∉ q.support) (hb : G.Adj v b) (hb' : b ∉ q.support) :
    ¬G.Adj a b := by
  classical
  intro hadj
  -- Pass to the bypass of `q`, a path whose support lies in that of `q`.
  have hsub := q.support_bypass_subset_support
  -- The paths `a — u — … — v` and `a — b` leave `a` with adjacent far ends, and `v` misses the
  -- edge `a — b`, so acyclicity puts `b` on the first path; but `b` is neither `a` nor on `q`.
  have hmem := hG.mem_support_of_ne_mem_support_of_adj_of_isPath
    (q.bypass_isPath.cons (fun h ↦ ha' (hsub h)) (h := ha.symm)) hadj.isPath_toWalk hb
    (by simp [hb.ne, ne_of_mem_of_not_mem q.end_mem_support ha'])
  simp only [Walk.support_cons, List.mem_cons, hadj.ne', false_or] at hmem
  exact hb' (hsub hmem)

/-- **A nonempty finite forest has a vertex of degree at most one**: an isolated vertex or a
leaf. -/
theorem IsAcyclic.exists_degree_le_one {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype V] [Nonempty V] (hG : G.IsAcyclic) : ∃ v, G.degree v ≤ 1 := by
  classical
  by_contra! h
  -- Every degree is at least two, so the degree sum `2 #E` is at least `2 #V`, while a forest has
  -- at most `#V - 1` edges.
  have he := hG.ncard_edgeSet_add_one_le_card
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at he
  have hle : ∑ _v : V, 2 ≤ ∑ v, G.degree v := Finset.sum_le_sum fun v _ ↦ h v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card] at hle
  omega

/-- **A forest with finitely many edges and an edge has a leaf**: a vertex of degree one. -/
theorem IsAcyclic.exists_degree_eq_one_of_ne_bot {V : Type*} {G : SimpleGraph V}
    [Finite G.edgeSet] [G.LocallyFinite] (hG : G.IsAcyclic) (h : G ≠ ⊥) :
    ∃ v, G.degree v = 1 := by
  classical
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp h
  have : Nonempty G.support := ⟨⟨a, G.mem_support.mpr ⟨b, hab⟩⟩⟩
  have : Fintype G.support := (finite_edgeSet_iff_finite_support.mp G.edgeSet.toFinite).fintype
  -- The forest induced on the finitely many non-isolated vertices has a vertex of degree at most
  -- one, and its degrees are those of `G`.
  obtain ⟨w, hw⟩ := (hG.induce G.support).exists_degree_le_one
  have heq : (G.induce G.support).degree w = G.degree w :=
    (Embedding.degree_eq_of_neighborSet_subset_range (f := Embedding.induce G.support) (v := w)
      fun x hx ↦ ⟨⟨x, G.mem_support.mpr ⟨w, hx.symm⟩⟩, rfl⟩).symm
  have hpos := (G.degree_pos_iff_mem_support (v := w)).mpr w.property
  exact ⟨w, by omega⟩

/-- **A graph with finitely many edges, an edge and no leaf contains a cycle**: a locally finite
graph with an edge and no vertex of degree one is not a forest. -/
theorem exists_isCycle_of_forall_degree_ne_one {V : Type*} {G : SimpleGraph V}
    [Finite G.edgeSet] [G.LocallyFinite] (h : ∀ v, G.degree v ≠ 1) (hG : G ≠ ⊥) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle :=
  not_isAcyclic_iff_exists_isCycle.mp fun hac ↦
    (hac.exists_degree_eq_one_of_ne_bot hG).elim fun v hv ↦ h v hv

/-- A permutation of a finite forest that sends every moved vertex to a neighbour is an
involution: its nontrivial cycles can only exchange the endpoints of an edge. -/
theorem IsAcyclic.involutive_of_forall_adj {V : Type*} {G : SimpleGraph V}
    [Finite V] (hG : G.IsAcyclic)
    (σ : Equiv.Perm V) (hadj : ∀ v, σ v ≠ v → G.Adj v (σ v)) :
    Function.Involutive σ := by
  classical
  -- On the vertices in cycles longer than two, successor and predecessor would be distinct
  -- neighbours. A nonempty induced forest cannot have this property at every vertex.
  let S := {v : V | σ (σ v) ≠ v}
  have hnext {v : V} (hv : v ∈ S) : σ v ∈ S := fun h ↦ hv (σ.injective h)
  have hprev {v : V} (hv : v ∈ S) : σ.symm v ∈ S := by
    intro h
    apply hv
    simpa using congrArg σ h
  have hmove {v : V} (hv : v ∈ S) : σ v ≠ v := by
    intro h
    exact hv (by rw [h, h])
  intro v
  by_contra hv
  let : Nonempty S := ⟨⟨v, hv⟩⟩
  let := Fintype.ofFinite S
  obtain ⟨w, hw⟩ := (hG.induce S).exists_degree_le_one
  let a : S := ⟨σ w.val, hnext w.property⟩
  let b : S := ⟨σ.symm w.val, hprev w.property⟩
  have ha : a ∈ (G.induce S).neighborFinset w := by
    simpa using hadj _ (hmove w.property)
  have hb : b ∈ (G.induce S).neighborFinset w := by
    simpa [b] using (hadj _ (hmove (hprev w.property))).symm
  have hab : a = b := (Finset.card_le_one.mp hw) a ha b hb
  apply w.property
  simpa [a, b] using congrArg (fun x : S ↦ σ x.val) hab

/-- A finite graph is acyclic exactly when every permutation of its vertices that sends every
moved vertex to a neighbour is an involution. On a graph with a cycle, rotating the vertices of
the cycle one step along it is such a permutation, and it is not an involution. -/
theorem isAcyclic_iff_forall_involutive {V : Type*} {G : SimpleGraph V} [Finite V] :
    G.IsAcyclic ↔
      ∀ σ : Equiv.Perm V, (∀ v, σ v ≠ v → G.Adj v (σ v)) → Function.Involutive σ := by
  classical
  refine ⟨fun hG σ ↦ hG.involutive_of_forall_adj σ, fun h v c hc ↦ ?_⟩
  -- The list `l` of the vertices `c.getVert (i + 1)`, `i < c.length`, has no duplicates; its
  -- `formPerm` moves each of them to the next vertex along the cycle.
  set l := c.support.tail
  have hnd : l.Nodup := hc.support_nodup
  have hlen : l.length = c.length := by simp [l]
  have h3 := hc.three_le_length
  have hget (i : ℕ) (hi : i < l.length) : l[i] = c.getVert (i + 1) := by
    simp only [l, List.getElem_tail]
    exact c.support_getElem_eq_getVert _
  have hadj (x : V) (hx : l.formPerm x ≠ x) : G.Adj x (l.formPerm x) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_formPerm_apply_ne hx)
    rw [List.formPerm_apply_getElem _ hnd, hget, hget]
    rcases (by omega : i + 1 < l.length ∨ i + 1 = l.length) with h' | h'
    · rw [Nat.mod_eq_of_lt h']
      exact c.adj_getVert_succ (by omega)
    · rw [h', Nat.mod_self, hlen, c.getVert_length]
      simpa using c.adj_getVert_succ (i := 0) (by omega)
  -- The rotation sends `l[0]` to `l[2] ≠ l[0]` in two steps.
  have h2 := h l.formPerm hadj (l[0]'(by omega))
  have hlt : 2 < l.length := by omega
  simp [List.formPerm_apply_getElem _ hnd, hnd.getElem_inj_iff, Nat.mod_eq_of_lt, hlt] at h2

/-- In an acyclic graph, an off-path neighbour `x` of the start of a path is not adjacent to any
later vertex of the path. -/
theorem IsAcyclic.not_adj_getVert_of_adj_start {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} (hG : G.IsAcyclic)
    (hp : p.IsPath) (hux : G.Adj u x) (hx : x ≠ p.snd) {i : ℕ} (hi0 : 0 < i) (hi : i ≤ p.length) :
    ¬G.Adj x (p.getVert i) := by
  have hx_support : x ∉ p.support := fun hxmem ↦ hx (hG.eq_snd_of_adj_start hp hux hxmem)
  intro hxy
  have h := hG.not_adj_getVert_of_add_one_lt (hp.cons hx_support (h := hux.symm)) (i := 0)
    (j := i + 1) (by omega) (by simpa using hi)
  exact h (by simpa using hxy)

/-- In an acyclic graph, an off-path neighbour `x` of the end of a path is not adjacent to any
earlier vertex of the path. -/
theorem IsAcyclic.not_adj_getVert_of_adj_end {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} (hG : G.IsAcyclic) (hp : p.IsPath) (hvx : G.Adj v x)
    (hx : x ≠ p.penultimate) {i : ℕ} (hi : i < p.length) :
    ¬G.Adj x (p.getVert i) := by
  have hget : p.reverse.getVert (p.length - i) = p.getVert i := by
    rw [p.getVert_reverse, Nat.sub_sub_self hi.le]
  rw [← hget]
  exact hG.not_adj_getVert_of_adj_start hp.reverse hvx
    (by simpa using hx) (Nat.sub_pos_of_lt hi) (by simp)

/-- In an acyclic graph, an off-path neighbour `x` of the start of a path (other than the path's
second vertex) is adjacent to the vertex `j` of the path exactly when `j = 0`. -/
theorem IsAcyclic.adj_getVert_iff_eq_zero {V : Type*}
    {G : SimpleGraph V} {u v x : V} {p : G.Walk u v} (hG : G.IsAcyclic)
    (hp : p.IsPath) (hux : G.Adj u x) (hx : x ≠ p.snd) {j : ℕ} (hj : j ≤ p.length) :
    G.Adj x (p.getVert j) ↔ j = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using hux.symm
  · exact iff_of_false (hG.not_adj_getVert_of_adj_start hp hux hx hj0 hj) hj0.ne'

/-- In an acyclic graph, an off-path neighbour `x` of the end of a path (other than the path's
penultimate vertex) is adjacent to the vertex `j` of the path exactly when `j` is the last
index. -/
theorem IsAcyclic.adj_getVert_iff_eq_length {V : Type*}
    {G : SimpleGraph V} {u v x : V} {p : G.Walk u v} (hG : G.IsAcyclic)
    (hp : p.IsPath) (hvx : G.Adj v x) (hx : x ≠ p.penultimate) {j : ℕ} (hj : j ≤ p.length) :
    G.Adj x (p.getVert j) ↔ j = p.length := by
  rcases hj.eq_or_lt with rfl | hlt
  · simpa using hvx.symm
  · exact iff_of_false (hG.not_adj_getVert_of_adj_end hp hvx hx hlt) hlt.ne

/-- In an acyclic graph, the two ends of a path `a - b - c` of length two are not adjacent: an
acyclic graph is triangle-free. -/
theorem IsAcyclic.not_adj_of_adj_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬G.Adj a c := by
  rcases eq_or_ne a c with rfl | hac
  · exact G.irrefl
  · exact G.isIndepSet_neighborSet_of_triangleFree hG.cliqueFree_three b hab.symm hbc hac

/-- **Contracting a degree-two vertex preserves acyclicity.** If `v` has exactly the two distinct
neighbours `a` and `b` in an acyclic graph `G`, then the contraction `G.contract a v`, whose edges
are those of `G - v` together with an edge `a - b`, is acyclic. -/
theorem isAcyclic_contract_degree_two {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {v a b : V} (hab : a ≠ b) (hnb : ∀ x, G.Adj v x ↔ x = a ∨ x = b) :
    (G.contract a v).IsAcyclic := by
  classical
  have ha : a ≠ v := fun h ↦ (G.ne_of_adj ((hnb a).mpr (Or.inl rfl))) h.symm
  have hb : b ≠ v := fun h ↦ (G.ne_of_adj ((hnb b).mpr (Or.inr rfl))) h.symm
  let a' : {x : V // x ≠ v} := ⟨a, ha⟩
  let b' : {x : V // x ≠ v} := ⟨b, hb⟩
  let H : SimpleGraph {x : V // x ≠ v} := G.comap Subtype.val
  have hH_acyc : H.IsAcyclic := hacyc.of_comap ⟨Subtype.val, Subtype.val_injective⟩
  have hnot_reach : ¬H.Reachable a' b' := by
    rintro ⟨p⟩
    let q : G.Walk a b := p.map ⟨Subtype.val, fun h ↦ h⟩
    have hv_not : v ∉ q.support := by
      intro hv
      rw [Walk.support_map, List.mem_map] at hv
      obtain ⟨x, -, hx⟩ := hv
      exact x.property hx
    let q₀ : G.Walk a b :=
      .cons ((hnb a).mpr (Or.inl rfl)).symm (.cons ((hnb b).mpr (Or.inr rfl)) .nil)
    have hq₀ : q₀.IsPath := by
      simp [q₀, Walk.isPath_def, ha, hb.symm, hab]
    have heq : q.toPath = ⟨q₀, hq₀⟩ := (hacyc.subsingleton_path _ _).elim _ _
    have hv₀ : v ∈ q₀.support := by simp [q₀]
    rw [← congrArg (fun r : G.Path a b ↦ (r : G.Walk a b).support) heq] at hv₀
    exact hv_not (Walk.support_toPath_subset_support q hv₀)
  have hsup : G.contract a v ≤ H ⊔ edge a' b' := by
    intro x y hxy
    rw [contract_adj, hnb, hnb] at hxy
    obtain ⟨hne, h | ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩⟩ := hxy
    · exact Or.inl h
    · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
    · rw [sup_adj, edge_adj]
      exact Or.inr ⟨Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩, hne⟩
    · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
    · rw [sup_adj, edge_adj]
      exact Or.inr ⟨Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩, hne⟩
  exact (hH_acyc.sup_edge_of_not_reachable hnot_reach).anti hsup

/-- A nonempty finite regular forest has degree at most one. -/
theorem IsAcyclic.degree_le_one_of_isRegularOfDegree
    {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype V] [Nonempty V] {d : ℕ}
    (hG : G.IsAcyclic) (hd : G.IsRegularOfDegree d) : d ≤ 1 := by
  obtain ⟨v, hv⟩ := hG.exists_degree_le_one
  exact hd.degree_eq v ▸ hv

/-- **A forest has a one-degenerate order.** A list on whose letters `G` induces a forest can be
rearranged into a one-degenerate order for `G`: peel off a letter joined to at most one other
letter, order the rest by induction, and put the peeled letter last. -/
theorem _root_.List.exists_perm_isOneDegenerateOrder {α : Type*} {G : SimpleGraph α}
    {l : List α} (hG : (G.induce {i | i ∈ l}).IsAcyclic) :
    ∃ S, S.Perm l ∧ List.IsOneDegenerateOrder G.Adj S := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, l.length = n := ⟨_, rfl⟩
  induction n generalizing l with
  | zero => exact ⟨[], by simp [List.length_eq_zero_iff.mp hn], List.isOneDegenerateOrder_nil⟩
  | succ n ih =>
    -- The induced forest is finite and nonempty, so some letter `s` is joined to at most one
    -- letter of `l`.
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l (List.ne_nil_of_length_eq_add_one hn)
    have : Nonempty {i | i ∈ l} := ⟨⟨a, ha⟩⟩
    have : Fintype {i | i ∈ l} := Set.Finite.fintype (List.finite_toSet l)
    obtain ⟨⟨s, hs⟩, hdeg⟩ := hG.exists_degree_le_one
    rw [← card_neighborFinset_eq_degree] at hdeg
    have hsub : {i | i ∈ l.erase s} ≤ {i | i ∈ l} := fun i hi ↦ List.mem_of_mem_erase hi
    obtain ⟨S, hS, hel⟩ := ih (hG.embedding (G.induceHomOfLE hsub))
      (by simp [List.length_erase_of_mem hs, hn])
    refine ⟨S ++ [s], ((List.perm_append_singleton s S).trans (hS.cons s)).trans
      (List.perm_cons_erase hs).symm, hel.append_singleton fun x hx y hy hsx hsy ↦ ?_⟩
    exact congrArg Subtype.val <| Finset.card_le_one.mp hdeg ⟨x, hsub (hS.subset hx)⟩
      (by simpa using hsx) ⟨y, hsub (hS.subset hy)⟩ (by simpa using hsy)


/-! ### Distances in forests and trees -/

/-- In a forest, let `w` be a vertex of the component of `u` that lies between `u` and `v`, that is,
`dist u w + dist w v = dist u v`. Then every walk from `u` to `v` visits `w`. -/
theorem IsAcyclic.mem_support_of_dist_add_dist_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u v w : V} (hw : G.dist u w + G.dist w v = G.dist u v)
    (huw : G.Reachable u w) (p : G.Walk u v) : w ∈ p.support := by
  classical
  obtain ⟨q, hq⟩ := huw.exists_walk_length_eq_dist
  obtain ⟨r, hr⟩ := (huw.symm.trans p.reachable).exists_walk_length_eq_dist
  have hqr : (q.append r).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_append, hq, hr, hw])
  have := hG.subsingleton_path u v
  have h : q.append r = p.bypass :=
    congrArg Subtype.val (Subsingleton.elim (⟨_, hqr⟩ : G.Path u v) ⟨_, p.bypass_isPath⟩)
  exact p.support_bypass_subset_support (h ▸ by simp)

/-- In a forest, every vertex `x` other than a root `r` in its component has exactly one
neighbour closer to `r`. -/
theorem IsAcyclic.existsUnique_adj_dist_lt {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r x : V} (hrx : G.Reachable r x) (hxr : x ≠ r) :
    ∃! y, G.Adj x y ∧ G.dist r y < G.dist r x := by
  classical
  obtain ⟨p, hp, hpdist⟩ := hrx.symm.exists_path_of_dist
  have hshort {y : V} (hxy : G.Adj x y) (hy : G.dist r y < G.dist r x) :
      ∃ q : G.Walk y r, (Walk.cons hxy q).IsPath := by
    obtain ⟨q, hq, hqdist⟩ := (hxy.reachable.symm.trans hrx.symm).exists_path_of_dist
    refine ⟨q, hq.cons fun hxq ↦ ?_⟩
    have hxq' : G.dist x r ≤ q.length :=
      (G.dist_le (q.dropUntil x hxq)).trans (q.length_dropUntil_le_length hxq)
    rw [hqdist, dist_comm (u := x) (v := r), dist_comm (u := y) (v := r)] at hxq'
    exact (not_le_of_gt hy) hxq'
  cases p with
  | nil => exact (hxr rfl).elim
  | @cons _ a _ hxa p =>
    have hlt : G.dist r a < G.dist r x := by
      rw [dist_comm (u := r) (v := a), dist_comm (u := r) (v := x), ← hpdist, Walk.length_cons]
      exact lt_of_le_of_lt (G.dist_le p) (Nat.lt_succ_self _)
    refine ⟨a, ⟨hxa, hlt⟩, fun y hy ↦ ?_⟩
    obtain ⟨q, hq⟩ := hshort hy.1 hy.2
    simpa only [Walk.snd_cons] using
      congrArg (fun p : G.Path x r ↦ (p : G.Walk x r).snd)
        ((hG.subsingleton_path x r).elim ⟨_, hq⟩ ⟨_, hp⟩)

open Finset in
/-- In a finite tree, a root `r` has no neighbour closer to `r`, and every other vertex has
exactly one. -/
theorem IsTree.card_filter_neighborFinset_dist_lt {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsTree) (r x : V) :
    #{y ∈ G.neighborFinset x | G.dist r y < G.dist r x} = if x = r then 0 else 1 := by
  split_ifs with hxr
  · subst hxr
    simp
  obtain ⟨y, hy, hunique⟩ := hG.isAcyclic.existsUnique_adj_dist_lt (hG.connected r x) hxr
  refine card_eq_one.2 ⟨y, ext fun z ↦ ?_⟩
  simp only [mem_filter, mem_neighborFinset, mem_singleton]
  exact ⟨fun hz ↦ hunique z hz, fun hz ↦ hz ▸ hy⟩

/-- The degrees of a finite tree sum to `2 (n - 1)`, twice its number of edges. -/
theorem IsTree.sum_degrees_eq {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsTree) : ∑ x, G.degree x = 2 * (Fintype.card V - 1) := by
  classical
  have := hG.card_edgeFinset
  rw [sum_degrees_eq_twice_card_edges]
  omega

/-- The oriented edges of a finite tree are one fewer than its vertices and edges together. -/
theorem IsTree.card_dart_add_one {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    Nat.card G.Dart + 1 = Nat.card V + Nat.card G.edgeSet := by
  classical
  have := Fintype.ofFinite V
  have := hG.card_edgeFinset
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

open Finset in
/-- In a finite tree, the neighbours of `x` split into those closer to a root `r` and those
farther from `r`: no neighbour is at the same distance. -/
theorem IsTree.card_filter_dist_lt_add_card_filter_dist_gt {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hG : G.IsTree) (r x : V) :
    #{y ∈ G.neighborFinset x | G.dist r y < G.dist r x} +
      #{y ∈ G.neighborFinset x | G.dist r x < G.dist r y} = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_filter_add_card_filter_not
    (s := G.neighborFinset x) (fun y ↦ G.dist r y < G.dist r x)]
  congr 2
  refine filter_congr fun y hy ↦ ?_
  have hne := hG.dist_ne_of_adj r ((mem_neighborFinset G x y).1 hy)
  omega

/-- The distance to a fixed vertex `u` is convex along the paths of a forest: at a vertex `a` it is
at most the average of its values at two different neighbours of `a`. -/
theorem IsAcyclic.two_mul_dist_le {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) (u : V) :
    2 * G.dist u a ≤ G.dist u b + G.dist u c := by
  by_cases hua : G.Reachable u a
  · have hb := hG.dist_eq_dist_add_one_of_adj_of_reachable u hab hua
    have hc := hG.dist_eq_dist_add_one_of_adj_of_reachable u hac hua
    by_contra! hlt
    -- Otherwise one neighbour is closer to `u` than `a`, and so is the other.
    have hau : a ≠ u := by
      rintro rfl
      simp at hlt
    exact hbc ((hG.existsUnique_adj_dist_lt hua hau).unique ⟨hab, by omega⟩ ⟨hac, by omega⟩)
  · simp [dist_eq_zero_of_not_reachable hua]

/-- In a forest, let `p` be a neighbour of `v` further from `s` than `v` is, and closer to `w`. Then
the geodesic from `s` to `w` passes through `v`. -/
theorem IsAcyclic.dist_eq_add_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {s v p w : V} (hvp : G.Adj v p) (hs : G.dist s p = G.dist s v + 1)
    (hw : G.dist v w = G.dist p w + 1) : G.dist s w = G.dist s v + G.dist v w := by
  have hpw : G.Reachable p w := hvp.reachable.symm.trans (by
    by_contra h
    rw [dist_eq_zero_of_not_reachable h] at hw
    omega)
  induction hn : G.dist p w generalizing v p with
  | zero =>
    obtain rfl := hpw.dist_eq_zero_iff.1 hn
    omega
  | succ n ih =>
    have hne : p ≠ w := by
      rintro rfl
      simp at hn
    obtain ⟨q, ⟨hpq, hq⟩, -⟩ := hG.existsUnique_adj_dist_lt hpw.symm hne
    rw [dist_comm, dist_comm (u := w)] at hq
    have hqp := hG.dist_eq_dist_add_one_of_adj_of_reachable w hpq hpw.symm
    rw [dist_comm, dist_comm (u := w) (v := q)] at hqp
    have hvq : v ≠ q := by
      rintro rfl
      omega
    -- The distance to `s` is convex along `v, p, q`, and changes by at most one at each step.
    have hconv := hG.two_mul_dist_le hvp.symm hpq hvq s
    have hstep := hpq.diff_dist_adj (u := s)
    have := ih hpq (by omega) (by omega) (hpq.reachable.symm.trans hpw) (by omega)
    omega

open Finset in
/-- The sum of the distances to all vertices is strictly convex along the paths of a finite forest:
at a vertex `a` it is less than the average of its values at two different neighbours of `a`.
Vertices outside the component of `a` do not contribute, since their distance to it is `0`. -/
theorem IsAcyclic.two_mul_sum_dist_lt {V : Type*} {G : SimpleGraph V} [Fintype V]
    (hG : G.IsAcyclic) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    2 * ∑ u, G.dist u a < ∑ u, G.dist u b + ∑ u, G.dist u c := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun u _ ↦ hG.two_mul_dist_le hab hac hbc u) ⟨a, mem_univ a, ?_⟩
  simp [dist_eq_one_iff_adj.2 hab, dist_eq_one_iff_adj.2 hac]

/-- A vertex of a finite forest has at most one neighbour whose sum of distances to all vertices is
at most its own. -/
theorem IsAcyclic.eq_of_adj_of_sum_dist_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    (hG : G.IsAcyclic) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hb : ∑ u, G.dist u b ≤ ∑ u, G.dist u a) (hc : ∑ u, G.dist u c ≤ ∑ u, G.dist u a) :
    b = c := by
  by_contra hbc
  have := hG.two_mul_sum_dist_lt hab hac hbc
  omega

/-- The number of children of the vertex `v` in the graph `G` rooted at `r`: the number of
neighbours of `v` that are farther from `r` than `v`. It is `0` when there are infinitely many, and
also when `v` is not reachable from `r`, since all the distances are then `0`. -/
noncomputable def childCount {V : Type*} (G : SimpleGraph V) (r v : V) : ℕ :=
  {u | G.Adj v u ∧ G.dist r v < G.dist r u}.ncard

/-- The defining formula of `SimpleGraph.childCount`. -/
theorem childCount_def {V : Type*} (G : SimpleGraph V) (r v : V) :
    G.childCount r v = {u | G.Adj v u ∧ G.dist r v < G.dist r u}.ncard := (rfl)

open Finset in
/-- At a vertex of finite degree, the number of children is the cardinality of a finite set of
neighbours. -/
theorem childCount_eq_card_filter {V : Type*} (G : SimpleGraph V) (r v : V)
    [Fintype (G.neighborSet v)] :
    G.childCount r v = #{u ∈ G.neighborFinset v | G.dist r v < G.dist r u} := by
  rw [childCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

/-- The root has as many children as neighbours. -/
theorem childCount_self {V : Type*} (G : SimpleGraph V) (r : V) :
    G.childCount r r = (G.neighborSet r).ncard := by
  rw [childCount_def]
  congr 1
  ext u
  simp only [dist_self, Set.mem_ofPred_eq, mem_neighborSet, and_iff_left_iff_imp]
  exact fun h ↦ h.reachable.pos_dist_of_ne h.ne

/-- An isomorphism of graphs preserves the numbers of children. -/
@[simp]
theorem Iso.childCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (r v : V) : H.childCount (f r) (f v) = G.childCount r v := by
  rw [childCount_def, childCount_def, ← Set.ncard_image_of_injective _ f.injective]
  congr 1
  ext w
  obtain ⟨u, rfl⟩ := f.surjective w
  simp [f.dist_eq, f.map_adj_iff]

/-- Relabelling the vertices by a bijection preserves the numbers of children. -/
@[simp]
theorem childCount_map {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) (r v : V) :
    (G.map e).childCount (e r) (e v) = G.childCount r v :=
  (Iso.map e G).childCount_eq r v

/-- In a forest, a vertex `v ≠ r` of finite degree that is reachable from the root `r` has one
neighbour, its parent, besides its children. When the degree is infinite, both numbers of vertices
are `0` by convention and the equality fails. -/
theorem IsAcyclic.childCount_add_one {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {r v : V}
    [Finite (G.neighborSet v)] (hrv : G.Reachable r v) (hv : v ≠ r) :
    G.childCount r v + 1 = (G.neighborSet v).ncard := by
  obtain ⟨y, hy, huniq⟩ := hG.existsUnique_adj_dist_lt hrv hv
  have hnbr : G.neighborSet v = insert y {u | G.Adj v u ∧ G.dist r v < G.dist r u} := by
    ext u
    rw [mem_neighborSet, Set.mem_insert_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases (hG.dist_ne_of_adj h hrv).lt_or_gt with hlt | hlt
      exacts [.inr ⟨h, hlt⟩, .inl (huniq u ⟨h, hlt⟩)]
    · rintro (rfl | h)
      exacts [hy.1, h.1]
  have hfin : {u | G.Adj v u ∧ G.dist r v < G.dist r u}.Finite :=
    (Set.toFinite (G.neighborSet v)).subset fun _ h ↦ h.1
  rw [childCount_def, hnbr, Set.ncard_insert_of_notMem (fun h ↦ (h.2.trans hy.2).false) hfin]

/-- **Edges and components.** A graph with `n` vertices, `m` edges and `c` connected components
has `n ≤ m + c`: a spanning forest has the same components and `n - c` edges. On an infinite
vertex type `n = 0`. -/
theorem card_le_ncard_edgeSet_add_card_connectedComponent {V : Type*} (G : SimpleGraph V) :
    Nat.card V ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  cases finite_or_infinite V
  swap
  · simp
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  have h := hF.ncard_edgeSet_add_card_connectedComponent
  have hE := Set.ncard_le_ncard (edgeSet_mono hF.le) G.edgeSet.toFinite
  omega

/-- **Acyclicity by counting.** A finite graph with `n` vertices, `m` edges and `c` connected
components is acyclic exactly when `m + c = n`. -/
theorem isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent {V : Type*} {G : SimpleGraph V}
    [Finite V] : G.IsAcyclic ↔ G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card V := by
  refine ⟨IsAcyclic.ncard_edgeSet_add_card_connectedComponent, fun h => ?_⟩
  -- A spanning forest `F ≤ G` has the components of `G` and `n - c` edges, hence all edges of `G`.
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  have hF' := hF.ncard_edgeSet_add_card_connectedComponent
  have hE : F.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le (edgeSet_mono hF.le) (by omega) G.edgeSet.toFinite
  rw [← edgeSet_inj.1 hE]
  exact hF.isAcyclic

/-- The finite case of `SimpleGraph.IsAcyclic.exists_adj_not_reachable_of_ncard_lt`. -/
private theorem IsAcyclic.exists_adj_not_reachable_of_ncard_lt_of_finite {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hH : H.IsAcyclic) (h : G.edgeSet.ncard < H.edgeSet.ncard) :
    ∃ u v, H.Adj u v ∧ ¬ G.Reachable u v := by
  by_contra! hcon
  -- Each component of `H` lies in a component of `G`, so `G` has at most as many components.
  have hc : Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent := by
    refine Nat.card_le_card_of_surjective
      (ConnectedComponent.lift (fun v ↦ G.connectedComponentMk v) fun v w p _ ↦
        ConnectedComponent.sound (p.reachable.of_forall_adj_reachable fun a b ↦ hcon a b)) ?_
    exact ConnectedComponent.ind fun v ↦ ⟨H.connectedComponentMk v, rfl⟩
  have h₁ := G.card_le_ncard_edgeSet_add_card_connectedComponent
  have h₂ := hH.ncard_edgeSet_add_card_connectedComponent
  omega

/-- **Augmentation of forests.** If a graph `G` with finitely many edges has fewer edges than a
forest `H` on the same vertices, then some edge of `H` joins two vertices not joined in `G`.
The finiteness of the edge set of `G` cannot be dropped: on an infinite vertex type, the complete
graph has the junk edge count `0`. -/
theorem IsAcyclic.exists_adj_not_reachable_of_ncard_lt {V : Type*} {G H : SimpleGraph V}
    (hH : H.IsAcyclic) (hG : G.edgeSet.Finite) (h : G.edgeSet.ncard < H.edgeSet.ncard) :
    ∃ u v, H.Adj u v ∧ ¬ G.Reachable u v := by
  -- Restrict both graphs to the finite set `S` of ends of their edges.
  have hH' : H.edgeSet.Finite := Set.finite_of_ncard_pos (by omega)
  set S : Set V := ⋃ e ∈ G.edgeSet ∪ H.edgeSet, {v | v ∈ e}
  have hS : S.Finite := (hG.union hH').biUnion fun e _ ↦
    e.ind fun a b ↦ (Set.toFinite {a, b}).subset fun v hv ↦ by simpa using hv
  have hmem : ∀ {K : SimpleGraph V}, K.edgeSet ⊆ G.edgeSet ∪ H.edgeSet →
      ∀ e ∈ K.edgeSet, ∀ v ∈ e, v ∈ S := fun hK e he v hv ↦
    Set.mem_biUnion (hK he) hv
  have hcard : ∀ {K : SimpleGraph V}, K.edgeSet ⊆ G.edgeSet ∪ H.edgeSet →
      (K.induce S).edgeSet.ncard = K.edgeSet.ncard := fun hK ↦ by
    rw [edgeSet_induce]
    refine Set.ncard_preimage_of_injective_subset_range
      (Sym2.map.injective Subtype.val_injective) fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨s(⟨a, hmem hK _ he a (Sym2.mem_mk_left a b)⟩,
        ⟨b, hmem hK _ he b (Sym2.mem_mk_right a b)⟩), rfl⟩
  have := hS.to_subtype
  obtain ⟨u, v, huv, hnr⟩ := (hH.induce S).exists_adj_not_reachable_of_ncard_lt_of_finite
    (by rwa [hcard Set.subset_union_left, hcard Set.subset_union_right])
  refine ⟨u, v, huv, fun ⟨p⟩ ↦ hnr ⟨p.induce S fun x hx ↦ ?_⟩⟩
  -- Every vertex of a walk of `G` ending in `S` is its end or lies on one of its edges.
  obtain rfl | ⟨e, he, hxe⟩ := Walk.mem_support_iff_exists_mem_edges.mp hx
  · exact v.property
  · exact hmem Set.subset_union_left e (p.edges_subset_edgeSet he) x hxe

/-- **Cycles are finite.** The graph with edge set `I` is acyclic exactly when the graph with
edge set `J` is acyclic for every finite `J ⊆ I`. -/
theorem isAcyclic_fromEdgeSet_iff_forall_finite {V : Type*} {I : Set (Sym2 V)} :
    (fromEdgeSet I).IsAcyclic ↔ ∀ J ⊆ I, J.Finite → (fromEdgeSet J).IsAcyclic := by
  refine ⟨fun h J hJ _ ↦ h.anti (fromEdgeSet_mono hJ), fun h ↦ ?_⟩
  by_contra hI
  obtain ⟨v, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hI
  -- The edges of a cycle form a finite subset of `I` that is not acyclic.
  have hsub : ∀ e ∈ c.edges, e ∈ (fromEdgeSet I).edgeSet := fun e he ↦ c.edges_subset_edgeSet he
  refine h {e | e ∈ c.edges} (fun e he ↦ (edgeSet_fromEdgeSet I ▸ hsub e he).1)
    c.edges.finite_toSet (c.transfer (fromEdgeSet {e | e ∈ c.edges}) fun e he ↦ ?_)
    (hc.transfer _)
  rw [edgeSet_fromEdgeSet]
  exact ⟨he, (edgeSet_fromEdgeSet I ▸ hsub e he).2⟩

/-- A graph with no edge between `s` and its complement is acyclic exactly when the graphs induced
on `s` and on the complement are. -/
theorem isAcyclic_iff_induce_and_induce_compl {V : Type*} {G : SimpleGraph V} {s : Set V}
    (h : ∀ v ∈ s, ∀ w ∉ s, ¬G.Adj v w) :
    G.IsAcyclic ↔ (G.induce s).IsAcyclic ∧ (G.induce sᶜ).IsAcyclic := by
  classical
  -- A cycle that starts in a set `t` which no edge leaves is a cycle of the graph induced on `t`.
  have key {t : Set V} (ht : ∀ v ∈ t, ∀ w ∉ t, ¬G.Adj v w) (hG : (G.induce t).IsAcyclic)
      {v : V} (hv : v ∈ t) (c : G.Walk v v) : ¬c.IsCycle := by
    have hc : ∀ x ∈ c.support, x ∈ t := fun x hx ↦
      (c.takeUntil x hx).reachable.imp_of_adj (p := (· ∈ t))
        (fun a b hab ha ↦ by_contra fun hb ↦ ht a ha b hb hab) hv
    exact fun hcyc ↦ hG _ (Walk.isCycle_induce (hc := hc).mpr hcyc)
  refine ⟨fun hG ↦ ⟨hG.induce s, hG.induce sᶜ⟩, fun hG v c ↦ ?_⟩
  by_cases hv : v ∈ s
  · exact key h hG.1 hv c
  · exact key (fun x hx y hy hxy ↦ h y (Set.notMem_compl_iff.mp hy) x hx hxy.symm) hG.2 hv c

/-- The only tree on two vertices is the complete graph. -/
@[simp]
theorem isTree_fin_two_iff {G : SimpleGraph (Fin 2)} : G.IsTree ↔ G = ⊤ := by
  refine ⟨fun hG ↦ ?_, ?_⟩
  · have h : G.Adj 0 1 := by
      obtain ⟨w, hw⟩ := hG.connected.preconnected.exists_adj_of_nontrivial 0
      obtain rfl : w = 1 := by have := hw.ne; omega
      exact hw
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h, h.symm]
  · rintro rfl
    rw [← pathGraph_two_eq_top]
    exact isTree_pathGraph_add_one 1

/-! ### Deleting and adding a leaf -/

section Leaf

variable {V : Type*} {ℓ u : V}

/-- Deleting a vertex of degree one from a tree leaves a tree. -/
theorem IsTree.induce_compl_singleton_of_degree_eq_one {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] (hG : G.IsTree) (hv : G.degree v = 1) :
    (G.induce ({v}ᶜ : Set V)).IsTree :=
  ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce _⟩

/-- Adding a leaf `ℓ` at `u` to a tree on `{ℓ}ᶜ` gives a tree. -/
theorem IsTree.spanningCoe_sup_edge (hu : u ≠ ℓ)
    {T : SimpleGraph ({ℓ}ᶜ : Set V)} (hT : T.IsTree) : (T.spanningCoe ⊔ edge ℓ u).IsTree := by
  have hℓ : ℓ ∉ ({ℓ}ᶜ : Set V) := Set.notMem_compl_iff.2 (Set.mem_singleton ℓ)
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨u, fun w => ?_⟩, ?_⟩
  · by_cases hw : w = ℓ
    · subst hw
      exact Adj.reachable (by simp [edge_adj, hu])
    · exact ((hT.connected ⟨u, hu⟩ ⟨w, hw⟩).map (Embedding.spanningCoe T).toHom).mono le_sup_left
  · -- A cycle of `T.spanningCoe` avoids `ℓ`, so it lifts to a cycle of `T`; and `ℓ` is isolated
    -- in `T.spanningCoe`, so adding the edge `ℓu` creates no cycle.
    have hT' : (T.spanningCoe.induce ({ℓ}ᶜ : Set V)).IsAcyclic := by
      rw [induce_spanningCoe]
      exact hT.isAcyclic
    refine IsAcyclic.sup_edge_of_not_reachable ?_
      fun _ c hc => hT' (c.induce _ fun x hx => ?_) (Walk.isCycle_induce.2 hc)
    · rintro ⟨_ | ⟨h, -⟩⟩
      · exact hu rfl
      · exact hℓ (Subgraph.mem_of_adj_spanningCoe T h)
    · obtain ⟨e, he, hxe⟩ := (c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).1 hx
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
      exact Subgraph.mem_of_adj_spanningCoe T (c.adj_of_mem_edges he)

/-- The trees on `V` in which `ℓ` is a leaf with neighbour `u` correspond to the trees on
`{ℓ}ᶜ`: the correspondence deletes `ℓ`, and its inverse adds `ℓ` back as a leaf at `u`. -/
@[expose, simps apply_coe symm_apply_coe]
def isTreeLeafEquiv (hu : u ≠ ℓ) :
    {T : SimpleGraph V // T.IsTree ∧ T.neighborSet ℓ = {u}} ≃
      {T : SimpleGraph ({ℓ}ᶜ : Set V) // T.IsTree} where
  toFun T := ⟨T.val.induce _, by
    have : Fintype (T.val.neighborSet ℓ) := by
      rw [T.property.2]
      infer_instance
    refine T.property.1.induce_compl_singleton_of_degree_eq_one ?_
    rw [← ncard_neighborSet, T.property.2, Set.ncard_singleton]⟩
  invFun T := ⟨T.val.spanningCoe ⊔ edge ℓ u, T.property.spanningCoe_sup_edge hu,
    neighborSet_spanningCoe_sup_edge T.val (Set.notMem_compl_iff.2 (Set.mem_singleton ℓ)) hu⟩
  left_inv T := Subtype.ext (spanningCoe_induce_sup_edge T.property.2)
  right_inv T := Subtype.ext
    (induce_spanningCoe_sup_edge T.val (Set.notMem_compl_iff.2 (Set.mem_singleton ℓ)))

end Leaf

end SimpleGraph
