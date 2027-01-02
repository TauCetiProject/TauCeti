/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Dist
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
public import TauCeti.Data.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Neighbours, automorphisms and distances in a cycle graph

For `m ≥ 2`, Mathlib's `SimpleGraph.cycleGraph m` joins two elements of `Fin m` exactly when they
differ by one and records the neighbour set of a vertex as the pair `{v - 1, v + 1}`; for `m ≥ 3`,
it computes the degree to be two. This file derives the weaker fact valid for every nonzero `m`
that an adjacent vertex is the successor or predecessor, and shows that there are at most the two
neighbours `v + 1` and `v - 1`; when `m ≥ 3`, they are distinct and really are neighbours. For
arguments about positions along a cycle it restates adjacency through the values of the
vertices in `ℕ`, with the wrap-around from `m - 1` to `0` made explicit. It also exhibits the
rotations and reflections of `Fin m` as automorphisms of the cycle graph, that a cycle graph on
at least four vertices has no triangle, and that the pentagon has no independent set of three
vertices. For `m ≠ 1`, deleting the edge `{0, m}` of the cycle graph on `Fin (m + 1)` leaves a
path graph. On at least three vertices, the canonical walk around the cycle graph is Eulerian.
The cycle graph is connected for every nonzero size, on at least three vertices it is
`2`-regular with maximum degree `2`, and the distance between two vertices is the shorter of the
two arcs joining them, so that the diameter is `⌊n / 2⌋`.

## Main results

* `SimpleGraph.connected_cycleGraph`: `C_n` is connected for `n ≥ 1`.
* `SimpleGraph.Preconnected.nonempty_iso_cycleGraph_of_natCard_le_two`: a preconnected graph on at
  most two vertices is a cycle graph.
* `SimpleGraph.edgeFinset_cycleGraph`: for `n ≥ 2`, the edges of `C_n` are the pairs `s(i, i + 1)`.
* `SimpleGraph.isRegularOfDegree_cycleGraph`, `SimpleGraph.maxDegree_cycleGraph`: for `n ≥ 3`,
  `C_n` is `2`-regular and has maximum degree `2`.
* `SimpleGraph.exists_ne_adj_adj_cycleGraph`, `SimpleGraph.exists_ne_not_adj_cycleGraph`: a vertex
  of `C_n` has two distinct neighbours for `n ≥ 3`, and a nonneighbour for `n ≥ 4`.
* `SimpleGraph.eq_of_adj_of_adj_cycleGraph`: for `n ≠ 4`, two distinct vertices of `C_n` have at
  most one common neighbour.
* `SimpleGraph.exists_adj_adj_not_adj_cycleGraph`: for `n ≥ 5`, every edge of `C_n` is the middle
  edge of an induced path on four vertices.
* `SimpleGraph.card_edgeFinset_cycleGraph`, `SimpleGraph.not_isBridge_cycleGraph`: for `n ≥ 3`,
  `C_n` has `n` edges, and none of them is a bridge.
* `SimpleGraph.cycleGraph_dist`: the distance in `C_n` is `min (|u - v|) (n - |u - v|)`.
* `SimpleGraph.diam_cycleGraph`: `C_n` has diameter `⌊n / 2⌋`.

* `TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj`: adjacent vertices differ by one.
* `TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj`: no vertex has three pairwise distinct neighbours,
  that is, every degree is at most two.
* `TauCeti.cycleGraph_adj_iff_val`: adjacency in terms of the values of the vertices in `ℕ`.
* `TauCeti.cycleGraph_adj_finRotate`: unless `m = 1`, a vertex is adjacent to its image under the
  rotation `finRotate m`.
* `TauCeti.cycleGraph_adj_add_one`: unless `m = 1`, a vertex is adjacent to its successor.
* `TauCeti.sym2Mk_add_one_injective`: unless `m = 2`, the unordered pairs `s(i, i + 1)` of elements
  of `Fin m` are distinct.
* `TauCeti.cycleGraphAddRightIso`, `TauCeti.cycleGraphSubLeftIso`: the rotations `v ↦ v + k` and
  the reflections `v ↦ k - v` are automorphisms of the cycle graph.
* `TauCeti.isVertexTransitive_cycleGraph`: every cycle graph is vertex-transitive.
* `TauCeti.cliqueFree_three_cycleGraph`: a cycle graph on at least four vertices has no triangle.
* `TauCeti.indepSetFree_three_cycleGraph_five`: the pentagon has no independent set of three
  vertices.
* `TauCeti.cycleGraph_deleteEdges_zero_last`: for `m ≠ 1`, deleting the edge `{0, m}` from the
  cycle graph on `Fin (m + 1)` gives the path graph.
* `TauCeti.cliqueNum_cycleGraph`: the clique number is the number of vertices for a cycle
  graph on at most three vertices, and two for a longer cycle graph.
* `SimpleGraph.cycleGraph.isEulerian_cycle` shows that the canonical walk around
  `cycleGraph (n + 3)` traverses every edge exactly once.
* `SimpleGraph.forall_cycleGraph_adj_imp_iff`: a map `ψ : Fin (n + 2) → V` maps the edges of the
  cycle to edges of `G` exactly when `ψ 0, ψ 1, …, ψ (n + 1), ψ 0` is a closed walk.
* `SimpleGraph.Embedding.adj_cycleGraph_iff`: adjacency between the vertices of an induced cycle
  whose size differs from one, in terms of their positions.
-/

public section

namespace TauCeti

open SimpleGraph

variable {m : ℕ} [NeZero m]

/-- **Adjacent vertices of a cycle graph differ by one.** -/
theorem eq_add_one_or_eq_add_one_of_cycleGraph_adj {u v : Fin m} (h : (cycleGraph m).Adj u v) :
    v = u + 1 ∨ u = v + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  obtain _ | n := n
  · exact absurd h cycleGraph_one_adj
  · have hv : v ∈ (cycleGraph (n + 2)).neighborSet u := h
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with hv | hv
    · exact Or.inr (by rw [hv, sub_add_cancel])
    · exact Or.inl hv

omit [NeZero m] in
/-- **No vertex of a cycle graph has three pairwise distinct neighbours**: every degree is at most
two. -/
theorem eq_or_eq_or_eq_of_cycleGraph_adj {i j j' j'' : Fin m} (h : (cycleGraph m).Adj i j)
    (h' : (cycleGraph m).Adj i j') (h'' : (cycleGraph m).Adj i j'') :
    j = j' ∨ j' = j'' ∨ j'' = j := by
  have : NeZero m := i.neZero
  rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj h with hj | hj <;>
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj h' with hj' | hj' <;>
      rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj h'' with hj'' | hj''
  · exact Or.inl (hj.trans hj'.symm)
  · exact Or.inl (hj.trans hj'.symm)
  · exact Or.inr (Or.inr (hj''.trans hj.symm))
  · exact Or.inr (Or.inl (add_right_cancel (hj'.symm.trans hj'')))
  · exact Or.inr (Or.inl (hj'.trans hj''.symm))
  · exact Or.inr (Or.inr (add_right_cancel (hj''.symm.trans hj)))
  · exact Or.inl (add_right_cancel (hj.symm.trans hj'))
  · exact Or.inl (add_right_cancel (hj.symm.trans hj'))

omit [NeZero m] in
/-- **Adjacency in a cycle graph in terms of values**: unless `m = 1`, two vertices `i` and `j` are
adjacent exactly when the value of one is the successor of the value of the other, or one of them is
`0` and the other is `m - 1`. -/
theorem cycleGraph_adj_iff_val (hm : m ≠ 1) {i j : Fin m} :
    (cycleGraph m).Adj i j ↔ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨
      ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = m) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = m) := by
  have : NeZero m := i.neZero
  have := i.isLt
  rw [cycleGraph_adj']
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Fin.sub_val_of_le h.le, Fin.coe_sub_iff_lt.2 h]
    omega
  · rw [sub_self, Fin.val_zero]
    omega
  · rw [Fin.sub_val_of_le h.le, Fin.coe_sub_iff_lt.2 h]
    omega

omit [NeZero m] in
/-- **A vertex of a cycle graph is adjacent to its image under the rotation `finRotate m`**, which
sends each vertex to the next one around the cycle, unless there is only one vertex. -/
theorem cycleGraph_adj_finRotate (hm : m ≠ 1) (v : Fin m) :
    (cycleGraph m).Adj v (finRotate m v) := by
  obtain _ | k := m
  · exact v.elim0
  rw [cycleGraph_adj_iff_val hm, coe_finRotate]
  split_ifs with h
  · rw [h, Fin.val_last]
    omega
  · omega

/-- **Consecutive vertices of a cycle graph are adjacent**, unless there is only one vertex. -/
theorem cycleGraph_adj_add_one (hm : m ≠ 1) (v : Fin m) : (cycleGraph m).Adj v (v + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  simpa only [finRotate_apply] using cycleGraph_adj_finRotate hm v

omit [NeZero m] in
/-- **A cycle graph on at least four vertices has no triangle.** -/
theorem cliqueFree_three_cycleGraph (hm : 4 ≤ m) : (cycleGraph m).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
  rw [cycleGraph_adj_iff_val (by omega)] at hab hac hbc
  have := a.isLt
  have := b.isLt
  have := c.isLt
  omega

/-- **The pentagon has no independent set of three vertices.** -/
theorem indepSetFree_three_cycleGraph_five : (cycleGraph 5).IndepSetFree 3 := by
  rw [← cliqueFree_compl]
  exact cliqueFree_three_iff.2 (by decide)

/-- The clique number of a cycle graph of length `n` is `n` for `n ≤ 3` and two otherwise. -/
theorem cliqueNum_cycleGraph (n : ℕ) :
    (cycleGraph n).cliqueNum = if n ≤ 3 then n else 2 := by
  by_cases hn : n ≤ 3
  · rw [ite_eq_left hn, cycleGraph_eq_top_iff.2 hn, cliqueNum_top, Nat.card_fin]
  · have : NeZero n := ⟨by omega⟩
    have hlo := (cycleGraph_adj_add_one (by omega : n ≠ 1) (0 : Fin n)).two_le_cliqueNum
    have hhi := (cliqueFree_three_cycleGraph (m := n) (by omega)).cliqueNum_lt
    rw [ite_eq_right hn]
    omega

/-! ## Rotations and reflections of a cycle graph -/

/-- **Rotation is an automorphism of a cycle graph**: the map `v ↦ v + k` moves every vertex `k`
steps around the cycle. -/
def cycleGraphAddRightIso (k : Fin m) : cycleGraph m ≃g cycleGraph m where
  toEquiv := Equiv.addRight k
  map_rel_iff' := by simp [cycleGraph_adj']

@[simp]
theorem cycleGraphAddRightIso_apply (k v : Fin m) : cycleGraphAddRightIso k v = v + k :=
  (rfl)

/-- The inverse of the rotation by `k` is the rotation by `-k`. -/
@[simp]
theorem cycleGraphAddRightIso_symm (k : Fin m) :
    (cycleGraphAddRightIso k).symm = cycleGraphAddRightIso (-k) :=
  RelIso.ext fun v ↦ (cycleGraphAddRightIso k).symm_apply_eq.mpr (by simp)

/-- Every cycle graph is vertex-transitive via rotations. -/
theorem isVertexTransitive_cycleGraph (n : ℕ) : (cycleGraph n).IsVertexTransitive := by
  refine isVertexTransitive_iff.2 fun u v ↦ ?_
  have := u.neZero
  refine ⟨cycleGraphAddRightIso (v - u), ?_⟩
  rw [cycleGraphAddRightIso_apply, add_comm u, sub_add_cancel]

/-- **Reflection is an automorphism of a cycle graph**: the map `v ↦ k - v` reverses the
orientation of the cycle. -/
def cycleGraphSubLeftIso (k : Fin m) : cycleGraph m ≃g cycleGraph m where
  toEquiv := Equiv.subLeft k
  map_rel_iff' := by simp [cycleGraph_adj', or_comm]

@[simp]
theorem cycleGraphSubLeftIso_apply (k v : Fin m) : cycleGraphSubLeftIso k v = k - v :=
  (rfl)

/-- A reflection of a cycle graph is an involution. -/
@[simp]
theorem cycleGraphSubLeftIso_symm (k : Fin m) :
    (cycleGraphSubLeftIso k).symm = cycleGraphSubLeftIso k :=
  RelIso.ext fun v ↦ (cycleGraphSubLeftIso k).symm_apply_eq.mpr (by simp)

/-- The unordered pairs `s(i, i + 1)`, for `i : Fin m`, are distinct, unless `m = 2`. -/
theorem sym2Mk_add_one_injective (hm : m ≠ 2) :
    Function.Injective fun i : Fin m ↦ s(i, i + 1) := by
  intro i j h
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
  · exact h
  · rcases Nat.lt_or_ge m 3 with h3 | h3
    · have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact Subsingleton.elim i j
    · exact absurd (h'.trans (eq_sub_of_add_eq h.symm)) (add_one_ne_sub_one h3 i)

end TauCeti

namespace SimpleGraph

variable {n : ℕ}

/-- The cycle graph `C_n` is connected for `n ≥ 1`. -/
theorem connected_cycleGraph [NeZero n] : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact connected_cycleGraph_add_one

/-- **Small connected graphs are cycle graphs.** A preconnected graph on at most two vertices is
isomorphic to the cycle graph on as many vertices. -/
theorem Preconnected.nonempty_iso_cycleGraph_of_natCard_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Preconnected) (hV : Nat.card V ≤ 2) :
    Nonempty (G ≃g cycleGraph (Nat.card V)) := by
  classical
  have := Fintype.ofFinite V
  have htop : G = ⊤ := by
    ext x y
    refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
    have : Nontrivial V := ⟨x, y, hxy⟩
    obtain ⟨z, hz⟩ := hG.exists_adj_of_nontrivial x
    -- A third vertex would be one too many.
    obtain rfl | hyz := eq_or_ne y z
    · exact hz
    have hcard := Finset.card_le_univ {x, y, z}
    rw [Finset.card_eq_three.mpr ⟨x, y, z, hxy, hz.ne, hyz, rfl⟩, ← Nat.card_eq_fintype_card]
      at hcard
    omega
  rw [htop, cycleGraph_eq_top_iff.mpr (by omega)]
  exact ⟨.completeGraph (Finite.equivFin V)⟩

/-- The edges of the cycle graph `C_n` with `n ≠ 1` are the pairs `s(i, i + 1)`. -/
theorem edgeFinset_cycleGraph [NeZero n] (hn : n ≠ 1) :
    (cycleGraph n).edgeFinset = Finset.univ.image fun i : Fin n ↦ s(i, i + 1) := by
  ext e
  induction e with
  | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨y, Sym2.eq_swap⟩
    · rw [← mem_edgeSet, ← hi, mem_edgeSet]
      exact TauCeti.cycleGraph_adj_add_one hn i

/-- The cycle on at least three vertices is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph (hn : 3 ≤ n) : (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact fun _ ↦ cycleGraph_degree_three_le

/-- A vertex of a cycle graph on at least three vertices has two distinct neighbours. -/
theorem exists_ne_adj_adj_cycleGraph (hn : 3 ≤ n) (i : Fin n) :
    ∃ j k, j ≠ k ∧ (cycleGraph n).Adj i j ∧ (cycleGraph n).Adj i k := by
  have h := isRegularOfDegree_cycleGraph hn i
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_two] at h
  obtain ⟨j, k, hjk, he⟩ := h
  refine ⟨j, k, hjk, ?_, ?_⟩ <;> rw [← mem_neighborFinset, he] <;> simp

/-- Two distinct vertices of a cycle graph have at most one common neighbour, unless the cycle has
length four. -/
theorem eq_of_adj_of_adj_cycleGraph (hn : n ≠ 4) {i j k l : Fin n} (hij : i ≠ j)
    (hki : (cycleGraph n).Adj k i) (hkj : (cycleGraph n).Adj k j)
    (hli : (cycleGraph n).Adj l i) (hlj : (cycleGraph n).Adj l j) : k = l := by
  rw [Ne, Fin.ext_iff] at hij
  have := i.isLt
  have := j.isLt
  rw [TauCeti.cycleGraph_adj_iff_val (by omega)] at hki hkj hli hlj
  rw [Fin.ext_iff]
  omega

/-- A vertex of a cycle graph on at least four vertices has a nonneighbour other than itself. -/
theorem exists_ne_not_adj_cycleGraph (hn : 4 ≤ n) (i : Fin n) :
    ∃ j, i ≠ j ∧ ¬(cycleGraph n).Adj i j := by
  refine ⟨if h : i.val + 2 < n then ⟨i + 2, h⟩ else ⟨i + 2 - n, by omega⟩, ?_, ?_⟩
  · rw [Ne, Fin.ext_iff]
    split_ifs <;> simp
    omega
  · rw [TauCeti.cycleGraph_adj_iff_val (by omega)]
    split_ifs <;> simp <;> omega

/-- An edge `ij` of a cycle graph on at least five vertices extends at both ends to an induced path
`k i j l` on four vertices. -/
theorem exists_adj_adj_not_adj_cycleGraph (hn : 5 ≤ n) {i j : Fin n}
    (hij : (cycleGraph n).Adj i j) :
    ∃ k l, (cycleGraph n).Adj i k ∧ (cycleGraph n).Adj j l ∧ k ≠ j ∧ l ≠ i ∧ k ≠ l ∧
      ¬(cycleGraph n).Adj k j ∧ ¬(cycleGraph n).Adj l i ∧ ¬(cycleGraph n).Adj k l := by
  have other (a b : Fin n) : ∃ c, c ≠ b ∧ (cycleGraph n).Adj a c := by
    obtain ⟨c, d, hcd, hc, hd⟩ := exists_ne_adj_adj_cycleGraph (by omega) a
    by_cases hcb : c = b
    exacts [⟨d, hcb ▸ hcd.symm, hd⟩, ⟨c, hcb, hc⟩]
  obtain ⟨k, hkj, hik⟩ := other i j
  obtain ⟨l, hli, hjl⟩ := other j i
  refine ⟨k, l, hik, hjl, hkj, hli, ?_⟩
  simp only [TauCeti.cycleGraph_adj_iff_val (show n ≠ 1 by omega), Ne, Fin.ext_iff] at *
  omega

/-- The cycle on at least three vertices has maximum degree `2`. -/
theorem maxDegree_cycleGraph (hn : 3 ≤ n) : (cycleGraph n).maxDegree = 2 := by
  have : NeZero n := ⟨by omega⟩
  exact (isRegularOfDegree_cycleGraph hn).maxDegree_eq

/-- Every walk in `C_n` from `u` to `v` has length at least `min (|u - v|) (n - |u - v|)`. -/
private theorem min_natDist_le_length {u v : Fin n} (p : (cycleGraph n).Walk u v) :
    min (Nat.dist u v) (n - Nat.dist u v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have hn : n ≠ 1 := by
      rintro rfl
      exact cycleGraph_one_adj h
    rw [TauCeti.cycleGraph_adj_iff_val hn] at h
    rw [Walk.length_cons]
    have := x.isLt
    have := z.isLt
    unfold Nat.dist at ih ⊢
    omega

/-- In `C_n`, the distance from `a` to `b ≥ a` is at most `b - a`. -/
private theorem cycleGraph_dist_le_sub {a b : Fin n} (h : a ≤ b) :
    (cycleGraph n).dist a b ≤ b - a := by
  simpa only [dist_pathGraph, Nat.dist_eq_sub_of_le h] using
    (preconnected_pathGraph n a b).dist_anti pathGraph_le_cycleGraph

/-- In `C_n`, the distance from `u` to `v` is at most `min (|u - v|) (n - |u - v|)`. -/
private theorem cycleGraph_dist_le_min (u v : Fin n) :
    (cycleGraph n).dist u v ≤ min (Nat.dist u v) (n - Nat.dist u v) := by
  have : NeZero n := NeZero.of_pos u.pos
  wlog h : u ≤ v generalizing u v
  · rw [dist_comm, Nat.dist_comm]
    exact this v u (le_of_not_ge h)
  have hconn := connected_cycleGraph (n := n)
  have hv := v.isLt
  let L : Fin n := ⟨n - 1, by omega⟩
  -- the edge between `0` and `n - 1` closes the cycle
  have hL : (cycleGraph n).dist 0 L ≤ 1 := by
    rcases eq_or_ne n 1 with hn | hn
    · have h0L : (0 : Fin n) = L := Fin.ext (by simp [L, hn])
      rw [← h0L, dist_self]
      exact zero_le_one
    · refine (dist_eq_one_iff_adj.2 ?_).le
      rw [TauCeti.cycleGraph_adj_iff_val hn]
      refine Or.inr (Or.inr (Or.inl ⟨by simp, ?_⟩))
      simp only [L]
      omega
  have h1 := cycleGraph_dist_le_sub h
  have h2 : (cycleGraph n).dist 0 u ≤ u := by
    simpa using cycleGraph_dist_le_sub (Fin.le_def.2 (by simp) : (0 : Fin n) ≤ u)
  have h3 : (cycleGraph n).dist v L ≤ n - 1 - v :=
    cycleGraph_dist_le_sub (show v ≤ L by rw [Fin.le_def]; simp only [L]; omega)
  have h4 : (cycleGraph n).dist u v ≤
      (cycleGraph n).dist 0 u + (cycleGraph n).dist 0 L + (cycleGraph n).dist v L := by
    have := hconn.dist_triangle (u := u) (v := 0) (w := v)
    have := hconn.dist_triangle (u := 0) (v := L) (w := v)
    have : (cycleGraph n).dist u 0 = (cycleGraph n).dist 0 u := dist_comm
    have : (cycleGraph n).dist L v = (cycleGraph n).dist v L := dist_comm
    omega
  rw [Fin.le_def] at h
  unfold Nat.dist
  omega

/-- **Distances in a cycle.** In the cycle graph `C_n`, the distance between `u` and `v` is the
shorter way around, `min (|u - v|) (n - |u - v|)`. -/
theorem cycleGraph_dist (u v : Fin n) :
    (cycleGraph n).dist u v = min (Nat.dist u v) (n - Nat.dist u v) := by
  have : NeZero n := NeZero.of_pos u.pos
  obtain ⟨p, hp⟩ := connected_cycleGraph.exists_walk_length_eq_dist u v
  exact (cycleGraph_dist_le_min u v).antisymm (hp ▸ min_natDist_le_length p)

/-- On at least three vertices, the cycle graph `C_n` has `n` edges. -/
theorem card_edgeFinset_cycleGraph (hn : 3 ≤ n) : (cycleGraph n).edgeFinset.card = n := by
  have h := (isRegularOfDegree_cycleGraph hn).two_mul_card_edgeFinset
  rw [Fintype.card_fin] at h
  omega

/-- On at least three vertices, no edge of the cycle graph `C_n` is a bridge. -/
theorem not_isBridge_cycleGraph (hn : 3 ≤ n) (e : Sym2 (Fin n)) : ¬(cycleGraph n).IsBridge e :=
  fun he ↦ he.not_isHamiltonian (isHamiltonian_cycleGraph hn)

/-- **The diameter of a cycle.** The cycle graph `C_n` has diameter `⌊n / 2⌋`: no distance exceeds
half the length of the cycle, and the vertex `⌊n / 2⌋` is at that distance from `0`. For `n ≤ 1`
both sides are `0`. -/
@[simp]
theorem diam_cycleGraph : (cycleGraph n).diam = n / 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    rw [diam, ediam_eq_zero_of_subsingleton, ENat.toNat_zero]
    omega
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := (cycleGraph n).exists_dist_eq_diam
    rw [← huv, cycleGraph_dist]
    omega
  · have h := (cycleGraph n).dist_le_diam (connected_iff_ediam_ne_top.1 connected_cycleGraph)
      (u := 0) (v := ⟨n / 2, by omega⟩)
    rw [cycleGraph_dist, Fin.val_zero, Nat.dist_comm, Nat.dist_zero_right, Fin.val_mk] at h
    omega

/-- The canonical walk around a cycle graph traverses every edge exactly once. -/
theorem cycleGraph.isEulerian_cycle {n : ℕ} : (cycleGraph.cycle n).IsEulerian := by
  refine Walk.isEulerian_iff_isTrail_and_length_eq_encard_edgeSet.2
    ⟨cycleGraph.isCycle_cycle.isTrail, ?_⟩
  rw [cycleGraph.length_cycle, ← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard,
    card_edgeFinset_cycleGraph (by omega)]

/-- A map `ψ : Fin (n + 2) → V` maps the edges of the cycle `cycleGraph (n + 2)` to edges of `G`
exactly when `ψ 0, ψ 1, …, ψ (n + 1), ψ 0` is a closed walk in `G`. -/
theorem forall_cycleGraph_adj_imp_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {ψ : Fin (n + 2) → V} :
    (∀ a b, (cycleGraph (n + 2)).Adj a b → G.Adj (ψ a) (ψ b)) ↔
      (∀ i : Fin (n + 1), G.Adj (ψ i.castSucc) (ψ i.succ)) ∧
        G.Adj (ψ (Fin.last (n + 1))) (ψ 0) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h _ _ (cycleGraph_adj.2 (Or.inr ?_)),
    h _ _ (cycleGraph_adj.2 (Or.inr ?_))⟩, fun ⟨h, hl⟩ a b hab ↦ ?_⟩
  · rw [← Fin.coeSucc_eq_succ, add_sub_cancel_left]
  · rw [← Fin.last_add_one, add_sub_cancel_left]
  -- every `x` is adjacent to `x + 1` along `ψ`
  have hstep (x : Fin (n + 2)) : G.Adj (ψ x) (ψ (x + 1)) := by
    induction x using Fin.lastCases with
    | last => rwa [Fin.last_add_one]
    | cast i => rw [Fin.coeSucc_eq_succ]; exact h i
  rcases cycleGraph_adj.1 hab with hab | hab
  · rw [sub_eq_iff_eq_add'] at hab
    rw [hab]
    exact (hstep b).symm
  · rw [sub_eq_iff_eq_add'] at hab
    rw [hab]
    exact hstep a

end SimpleGraph

namespace SimpleGraph.Embedding

variable {V : Type*} {G : SimpleGraph V}

/-- Adjacency between the vertices of an induced cycle whose size differs from one, by position. -/
theorem adj_cycleGraph_iff {n : ℕ} (f : cycleGraph n ↪g G) (hn : n ≠ 1) {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) ↔
      j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n) := by
  rw [f.map_adj_iff, TauCeti.cycleGraph_adj_iff_val hn]

end SimpleGraph.Embedding

namespace TauCeti

open SimpleGraph

/-- **Deleting an edge of a cycle leaves a path.** For `m ≠ 1`, removing the edge between `0` and
`m` from the cycle graph on `Fin (m + 1)` gives the path graph `0 - 1 - ⋯ - m`. For `m = 1` the
cycle graph is `K₂` and the deletion is edgeless. -/
theorem cycleGraph_deleteEdges_zero_last {m : ℕ} (hm : m ≠ 1) :
    (cycleGraph (m + 1)).deleteEdges {s(0, Fin.last m)} = pathGraph (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · -- both graphs live on the one vertex of `Fin 1`
    ext i j
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
  ext i j
  rw [deleteEdges_adj, cycleGraph_adj_iff_val (by omega), pathGraph_adj,
    Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
    Fin.val_zero, Fin.val_last]
  omega

end TauCeti
