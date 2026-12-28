/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Arborescence
public import TauCeti.Combinatorics.Tree.Plane.Address
public import TauCeti.Data.List.AddressDist

/-!
# The graph of a plane tree

The vertices of a plane tree `t` are its Ulam–Harris addresses, `TauCeti.TreeVertex t`. The parent
of the vertex `u ++ [j]` is `u`, and the root `[]` is its own parent. This parent map is an
arborescence converging to the root, so joining every vertex to its parent makes the vertices of
`t` into a tree in the sense of Mathlib's `SimpleGraph.IsTree`. This is the passage from plane
trees, whose children are ordered, to trees as graphs.

## Main definitions

* `TauCeti.PlaneTree.parent t`: the parent map on the vertices of `t`.
* `TauCeti.PlaneTree.childEquiv t u`: the children of the vertex `u`, numbered in their order.
* `TauCeti.PlaneTree.graph t`: the graph on the vertices of `t` in which every vertex is joined to
  its parent.

## Main results

* `TauCeti.PlaneTree.isArborescence_parent`: following parents leads to the root.
* `TauCeti.PlaneTree.map_graph`: relabelling the vertices of the graph amounts to relabelling the
  root and the parent map.
* `TauCeti.PlaneTree.isTree_graph`: the graph of a plane tree is a tree.
* `TauCeti.PlaneTree.dist_graph`: the distance of two vertices `u` and `v` is
  `List.addressDist u v = |u| + |v| - 2 |u ∧ v|`, with `u ∧ v` their longest common prefix.
  `TauCeti.PlaneTree.dist_graph_default`: the distance from the root to a vertex is the length of
  its address.
* `TauCeti.PlaneTree.childCount_graph`: the numbers of children in the graph are those in the plane
  tree.

## References

* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  modules `BGW.Tree.VertexGraphTree` (theorem `vertexGraph_isTree`) and `BGW.Tree.GraphMetric`
  (theorem `vertexGraph_dist`): an earlier Lean formalization of the graph of a plane tree and of
  its distance, by the same two inequalities.
-/

public section

namespace TauCeti.PlaneTree

variable {α V : Type*}

/-- The parent of a vertex of a plane tree, which drops the last letter of its address. The root is
its own parent. -/
def parent (t : PlaneTree α) (u : TreeVertex t) : TreeVertex t :=
  ⟨u.val.dropLast, dropLast_mem_vertices u.property⟩

/-- The address of the parent drops the last letter. -/
@[simp] theorem val_parent (t : PlaneTree α) (u : TreeVertex t) :
    (t.parent u).val = u.val.dropLast := (rfl)

/-- The root is its own parent. -/
@[simp] theorem parent_default (t : PlaneTree α) : t.parent default = default :=
  Subtype.ext (by simp)

/-- The ancestor `k` generations above `u` drops the last `k` letters of its address. It is the root
when `k` is at least the length of `u`. -/
@[simp] theorem val_iterate_parent (t : PlaneTree α) (k : ℕ) (u : TreeVertex t) :
    (t.parent^[k] u).val = u.val.take (u.val.length - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', val_parent, ih,
      List.dropLast_take (Nat.sub_le _ _), Nat.sub_sub]

/-- Following parents from any vertex of a plane tree leads to the root. -/
theorem isArborescence_parent (t : PlaneTree α) : IsArborescence default t.parent :=
  isArborescence_def.2 ⟨t.parent_default, fun u ↦ ⟨u.val.length, Subtype.ext (by simp)⟩⟩

/-- The vertices other than the root with parent `u` are the vertices `u ++ [j]`. -/
theorem ne_default_and_parent_eq_iff {t : PlaneTree α} {u w : TreeVertex t} :
    w ≠ default ∧ t.parent w = u ↔ ∃ j, w.val = u.val ++ [j] := by
  rw [← TreeVertex.val_eq_nil_iff.ne, Subtype.ext_iff, val_parent]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨w.val.getLast h, by rw [← h', List.dropLast_append_getLast]⟩
  · rintro ⟨j, h⟩
    simp [h]

/-- In a tree with at least two vertices, the root has a child. -/
theorem exists_ne_default_and_parent_eq_default {t : PlaneTree α} (ht : 1 < t.size) :
    ∃ w, w ≠ default ∧ t.parent w = default := by
  obtain ⟨a, _ | ⟨s, ts⟩⟩ := t
  · simp at ht
  · exact ⟨⟨[1], by simp⟩, ne_default_and_parent_eq_iff.2 ⟨1, by simp⟩⟩

/-- The children of a vertex `u`, numbered from `0` in their order: `j` is sent to the child
`u ++ [j + 1]`. -/
noncomputable def childEquiv (t : PlaneTree α) (u : TreeVertex t) :
    Fin (t.degreeAt u.val) ≃ {w : TreeVertex t // w ≠ default ∧ t.parent w = u} :=
  .ofBijective (fun j ↦ ⟨⟨u.val ++ [j.val + 1], append_singleton_mem_vertices_iff.2 (by omega)⟩,
      ne_default_and_parent_eq_iff.2 ⟨_, rfl⟩⟩) <| by
    constructor
    · intro i j h
      simpa [Subtype.ext_iff, Fin.ext_iff] using h
    · rintro ⟨w, hw⟩
      obtain ⟨j, hj⟩ := ne_default_and_parent_eq_iff.1 hw
      have := append_singleton_mem_vertices_iff.1 (hj ▸ w.property)
      exact ⟨⟨j - 1, by omega⟩, by simp [Subtype.ext_iff, hj]; omega⟩

/-- The address of the child numbered `j`. -/
@[simp] theorem val_childEquiv (t : PlaneTree α) (u : TreeVertex t) (j : Fin (t.degreeAt u.val)) :
    (t.childEquiv u j).val.val = u.val ++ [j.val + 1] := (rfl)

/-- The number of vertices other than the root with parent `u` is the number of children of
`u`. -/
theorem natCard_parent_eq (t : PlaneTree α) (u : TreeVertex t) :
    Nat.card {w : TreeVertex t // w ≠ default ∧ t.parent w = u} = t.degreeAt u.val := by
  rw [← Nat.card_congr (t.childEquiv u), Nat.card_fin]

/-- The graph of a plane tree: its vertices are those of the tree, and every vertex other than the
root is joined to its parent. -/
def graph (t : PlaneTree α) : SimpleGraph (TreeVertex t) := parentGraph default t.parent

/-- The defining formula of `TauCeti.PlaneTree.graph`. -/
theorem graph_def (t : PlaneTree α) : t.graph = parentGraph default t.parent := (rfl)

/-- The graph of a labelled plane tree, given by the relabelled parent map. -/
theorem map_graph (t : PlaneTree α) (φ : TreeVertex t ≃ V) :
    t.graph.map φ = parentGraph (φ default) (φ.conj t.parent) := by
  rw [graph_def, map_parentGraph]

/-- Two vertices of a plane tree are adjacent when one is a child of the other. -/
@[simp] theorem graph_adj {t : PlaneTree α} {u w : TreeVertex t} :
    t.graph.Adj u w ↔ (∃ j, w.val = u.val ++ [j]) ∨ ∃ j, u.val = w.val ++ [j] := by
  rw [graph, parentGraph_adj, ne_default_and_parent_eq_iff, ne_default_and_parent_eq_iff,
    or_comm (a := ∃ j, u.val = _), and_iff_right_iff_imp]
  rintro (⟨j, h⟩ | ⟨j, h⟩) rfl <;> simp at h

/-- The graph of a plane tree is a tree. -/
theorem isTree_graph (t : PlaneTree α) : t.graph.IsTree :=
  t.isArborescence_parent.isTree_parentGraph

/-- **The graph distance in a plane tree.** The distance of two vertices `u` and `v` is
`List.addressDist u v = |u| + |v| - 2 |u ∧ v|`, where `u ∧ v`, the longest common prefix of the two
addresses, is their most recent common ancestor. -/
theorem dist_graph (t : PlaneTree α) (u v : TreeVertex t) :
    t.graph.dist u v = u.val.addressDist v.val := by
  apply le_antisymm
  · -- Go up from `u` to the most recent common ancestor, then down to `v`.
    set k := u.val.commonPrefixLength v.val
    have hu := u.val.commonPrefixLength_le_length_left v.val
    have hv := u.val.commonPrefixLength_le_length_right v.val
    have hw : t.parent^[u.val.length - k] u = t.parent^[v.val.length - k] v := Subtype.ext <| by
      rw [val_iterate_parent, val_iterate_parent, Nat.sub_sub_self hu, Nat.sub_sub_self hv,
        List.take_commonPrefixLength_eq]
    have h1 := dist_parentGraph_iterate_le t.parent_default (u.val.length - k) u
    have h2 := dist_parentGraph_iterate_le t.parent_default (v.val.length - k) v
    have h3 := t.isTree_graph.connected.dist_triangle (u := u)
      (v := t.parent^[u.val.length - k] u) (w := v)
    have h4 := u.val.addressDist_add_two_mul_commonPrefixLength v.val
    rw [← graph_def] at h1 h2
    rw [← hw, SimpleGraph.dist_comm] at h2
    omega
  · -- Each step of a path moves by `1` for `List.addressDist`.
    obtain ⟨p, hp⟩ := t.isTree_graph.connected.exists_walk_length_eq_dist u v
    rw [← hp]
    clear hp
    induction p with
    | nil => simp
    | @cons u w v h p ih =>
      have h1 : u.val.addressDist w.val = 1 := by
        rcases graph_adj.1 h with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [hj]
      have := u.val.addressDist_triangle w.val v.val
      rw [SimpleGraph.Walk.length_cons]
      omega

/-- The distance from the root to a vertex in the graph of a plane tree is the length of the address
of the vertex. -/
@[simp] theorem dist_graph_default (t : PlaneTree α) (u : TreeVertex t) :
    t.graph.dist default u = u.val.length := by
  simp [dist_graph]

/-- The graph of a plane tree has finite diameter. So `SimpleGraph.dist_le_diam` applies: two
vertices are at distance at most `t.graph.diam`. -/
theorem ediam_graph_ne_top (t : PlaneTree α) : t.graph.ediam ≠ ⊤ :=
  SimpleGraph.connected_iff_ediam_ne_top.1 t.isTree_graph.connected

/-- The number of children of a vertex in the graph of a plane tree rooted at its root is its degree
in the plane tree. -/
@[simp] theorem childCount_graph (t : PlaneTree α) (u : TreeVertex t) :
    t.graph.childCount default u = t.degreeAt u.val := by
  rw [graph, t.isArborescence_parent.childCount_parentGraph, natCard_parent_eq]

end TauCeti.PlaneTree
