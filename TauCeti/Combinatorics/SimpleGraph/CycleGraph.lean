/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import TauCeti.Combinatorics.SimpleGraph.Transitive
public import TauCeti.Data.Fin.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Neighbours in a cycle graph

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

## Main results

* `TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj`: adjacent vertices differ by one.
* `TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj`: no vertex has three pairwise distinct neighbours,
  that is, every degree is at most two.
* `TauCeti.cycleGraph_adj_add_one`: on at least three vertices a vertex is adjacent to its
  successor.
* `TauCeti.cycleGraph_adj_iff_val`: adjacency in terms of the values of the vertices in `ℕ`.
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

/-- **Consecutive vertices of a cycle graph on at least three vertices are adjacent.** -/
theorem cycleGraph_adj_add_one (hm : 3 ≤ m) (v : Fin m) : (cycleGraph m).Adj v (v + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hv : v + 1 ∈ (cycleGraph (n + 2)).neighborSet v := by
    rw [cycleGraph_neighborSet]
    exact Set.mem_insert_of_mem _ rfl
  exact hv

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
    have hlo := (cycleGraph_adj_add_one (by omega : 3 ≤ n) (0 : Fin n)).two_le_cliqueNum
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

end TauCeti

namespace SimpleGraph

/-- The canonical walk around a cycle graph traverses every edge exactly once. -/
theorem cycleGraph.isEulerian_cycle {n : ℕ} : (cycleGraph.cycle n).IsEulerian := by
  have hreg : (cycleGraph (n + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hcard := hreg.two_mul_card_edgeFinset
  rw [Fintype.card_fin] at hcard
  refine Walk.isEulerian_iff_isTrail_and_length_eq_encard_edgeSet.2
    ⟨cycleGraph.isCycle_cycle.isTrail, ?_⟩
  rw [cycleGraph.length_cycle, ← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (by omega : n + 3 = (cycleGraph (n + 3)).edgeFinset.card)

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
