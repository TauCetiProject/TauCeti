/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Contour
public import TauCeti.Combinatorics.Tree.Plane.HeightFunction
public import TauCeti.Data.List.CommonPrefix
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Defs
import TauCeti.Data.List.FindIdx
import TauCeti.Data.List.GetD
import TauCeti.Data.List.Lex
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The depth-first walk on the vertices of a plane tree

The depth-first walk around a plane tree starts at the root, crosses every edge once in each
direction and visits the children of a vertex in their order. `TauCeti.PlaneTree.contourAddresses`
is the list of the Ulam–Harris addresses that it visits: consecutive addresses are those of a
vertex and one of its children, in either order (`TauCeti.PlaneTree.isChain_contourAddresses`),
and every vertex is visited (`TauCeti.PlaneTree.mem_contourAddresses`). The contour
`TauCeti.PlaneTree.contour` is the list of the depths of these addresses
(`TauCeti.PlaneTree.map_length_contourAddresses`). The depth of a vertex does not determine the
vertex, so statements on the vertex visited at a given step need the addresses.
`TauCeti.PlaneTree.contourAddr t i` is the address visited at the step `i`.

## Main results

* `TauCeti.PlaneTree.count_contourAddresses`: a vertex is visited once more than its number of
  children. `TauCeti.PlaneTree.card_filter_contourAddr_eq` counts the steps that leave a vertex.
* `TauCeti.PlaneTree.contourAddr_idxOf_sub_one`: a vertex other than the root is first visited from
  its parent. `TauCeti.PlaneTree.exists_contourAddr_eq_and_contourAddr_add_one_eq`: each step is
  also made in the opposite direction.
* `TauCeti.PlaneTree.idxOf_contourAddresses_add_length`: if a vertex `u` has index `i` in
  depth-first order, the walk first visits it at the step `2 * i - u.length`.
  `TauCeti.PlaneTree.idxOf_contourAddresses_getD_vertices` and
  `TauCeti.PlaneTree.contour_getD_two_mul_sub` state this with the height function `H`: the first
  visit of the `i`-th vertex is at the step `2 * i - H_i`, where the contour equals `H_i`.
* `TauCeti.PlaneTree.isLeast_contour_Icc_idxOf`: between the first visits of two vertices `u ≤ v`,
  the least value of the contour is the length of the longest common prefix of `u` and `v`, which
  is the depth of their most recent common ancestor.
  `TauCeti.PlaneTree.isLeast_contour_commonAncestor` states it for the `i`-th and the `j`-th
  vertices.

So the distance `|u| + |v| - 2 * |u ∧ v|` between two vertices of the tree, with `u ∧ v` their
longest common prefix, is read on the contour at and between their first visits.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249, for the
  walk and the contour.
-/

public section

namespace TauCeti

variable {α : Type*}

mutual
/-- The addresses visited by the depth-first walk around a plane tree, which starts and ends at
the root `[]` and returns to a vertex after the visit of each of its children. -/
def PlaneTree.contourAddresses : PlaneTree α → List (List ℕ)
  | .node _ ts => [] :: PlaneForest.childContourAddresses ts 1
/-- The part of the depth-first walk after its start at the root `[]`, when the subtrees at the
children of the root are the trees of a forest, numbered `i, i + 1, …`: the walk around each tree
followed by a return to the root. -/
def PlaneForest.childContourAddresses : PlaneForest α → ℕ → List (List ℕ)
  | [], _ => []
  | t :: ts, i =>
    t.contourAddresses.map (i :: ·) ++ [] :: PlaneForest.childContourAddresses ts (i + 1)
end

namespace PlaneForest

@[simp] theorem childContourAddresses_nil (i : ℕ) :
    childContourAddresses ([] : PlaneForest α) i = [] := by
  rw [childContourAddresses]

@[simp] theorem childContourAddresses_cons (t : PlaneTree α) (ts : PlaneForest α) (i : ℕ) :
    childContourAddresses (t :: ts) i =
      t.contourAddresses.map (i :: ·) ++ [] :: childContourAddresses ts (i + 1) := by
  rw [childContourAddresses]

end PlaneForest

namespace PlaneTree

@[simp] theorem contourAddresses_node (a : α) (ts : PlaneForest α) :
    (node a ts).contourAddresses = [] :: PlaneForest.childContourAddresses ts 1 := by
  rw [contourAddresses]

/-- The walk around a tree with one vertex stays at the root. -/
@[simp] theorem contourAddresses_leaf (a : α) : (leaf a).contourAddresses = [[]] := by
  simp [leaf_def]

/-- The walk starts at the root. -/
@[simp] theorem head?_contourAddresses (t : PlaneTree α) :
    t.contourAddresses.head? = some [] := by
  cases t
  simp

end PlaneTree

mutual
/-- The contour of a tree is the list of the depths of the addresses visited by the walk. -/
@[simp] theorem PlaneTree.map_length_contourAddresses :
    ∀ t : PlaneTree α, t.contourAddresses.map List.length = t.contour
  | .node a ts => by simp [PlaneForest.map_length_childContourAddresses ts]
/-- After its start at the root, the walk visits the depths of the trees of the forest raised by
one, with a return to the depth `0` after each of them. -/
@[simp] theorem PlaneForest.map_length_childContourAddresses :
    ∀ (ts : PlaneForest α) (i : ℕ), (PlaneForest.childContourAddresses ts i).map List.length =
      ts.flatMap fun t ↦ t.contour.map Nat.succ ++ [0]
  | [], i => by simp
  | t :: ts, i => by
    simp [← PlaneTree.map_length_contourAddresses t,
      PlaneForest.map_length_childContourAddresses ts, Function.comp_def]
end

mutual
/-- The walk visits exactly the vertices of the tree. -/
@[simp] theorem PlaneTree.mem_contourAddresses :
    ∀ {t : PlaneTree α} {u : List ℕ}, u ∈ t.contourAddresses ↔ u ∈ t.vertices
  | .node a ts, u => by
    rw [PlaneTree.contourAddresses_node, PlaneTree.vertices_node, List.mem_cons, List.mem_cons,
      PlaneForest.mem_childContourAddresses]
    tauto
/-- After its start at the root, the walk visits the vertices of the trees of the forest, and the
root again if the forest is nonempty. -/
@[simp] theorem PlaneForest.mem_childContourAddresses :
    ∀ {ts : PlaneForest α} {i : ℕ} {u : List ℕ}, u ∈ PlaneForest.childContourAddresses ts i ↔
      u ∈ PlaneForest.verticesFrom ts i ∨ u = [] ∧ ts ≠ []
  | [], i, u => by simp
  | t :: ts, i, u => by
    simp only [PlaneForest.childContourAddresses_cons, PlaneForest.verticesFrom_cons,
      List.mem_append, List.mem_map, List.mem_cons, PlaneTree.mem_contourAddresses (t := t),
      PlaneForest.mem_childContourAddresses (ts := ts)]
    by_cases hu : u = [] <;> simp [hu]
end

namespace PlaneTree

/-- The walk around a tree with `n` vertices has `2 * n - 1` visits. -/
@[simp] theorem length_contourAddresses (t : PlaneTree α) :
    t.contourAddresses.length = 2 * t.size - 1 := by
  rw [← length_contour, ← map_length_contourAddresses, List.length_map]

/-- The walk ends at the root. -/
@[simp] theorem getLast?_contourAddresses (t : PlaneTree α) :
    t.contourAddresses.getLast? = some [] := by
  have h := getLast?_contour t
  rw [← map_length_contourAddresses, List.getLast?_map, Option.map_eq_some_iff] at h
  obtain ⟨u, hu, h0⟩ := h
  rwa [List.length_eq_zero_iff.1 h0] at hu

end PlaneTree

/-- After its start at the root, the walk around a forest with `n` vertices makes `2 * n` visits:
two for each edge, counting the edges from the root to the trees of the forest. -/
@[simp] theorem PlaneForest.length_childContourAddresses (ts : PlaneForest α) (i : ℕ) :
    (PlaneForest.childContourAddresses ts i).length = 2 * ts.size := by
  rw [← List.length_map (f := List.length), map_length_childContourAddresses,
    ← length_paddedForestContour, paddedForestContour_def]
  simp [List.length_flatMap]

mutual
/-- Each step of the walk goes from a vertex to one of its children or to its parent. -/
theorem PlaneTree.isChain_contourAddresses : ∀ t : PlaneTree α,
    t.contourAddresses.IsChain fun u v ↦ (∃ j, v = u ++ [j]) ∨ ∃ j, u = v ++ [j]
  | .node a ts => by
    rw [PlaneTree.contourAddresses_node]
    exact PlaneForest.isChain_nil_cons_childContourAddresses ts 1
/-- Each step of the walk around a tree with children numbered from `i` goes from a vertex to one
of its children or to its parent. -/
private theorem PlaneForest.isChain_nil_cons_childContourAddresses :
    ∀ (ts : PlaneForest α) (i : ℕ), ([] :: PlaneForest.childContourAddresses ts i).IsChain
      fun u v ↦ (∃ j, v = u ++ [j]) ∨ ∃ j, u = v ++ [j]
  | [], i => by simp
  | t :: ts, i => by
    rw [PlaneForest.childContourAddresses_cons, ← List.cons_append]
    refine List.IsChain.append (List.IsChain.cons ?_ ?_)
      (PlaneForest.isChain_nil_cons_childContourAddresses ts (i + 1)) ?_
    · exact List.isChain_map_of_isChain _ (by simp) (PlaneTree.isChain_contourAddresses t)
    · simp
    · simp [List.getLast?_cons]
end

mutual
/-- The walk visits each vertex once more than its number of children. -/
theorem PlaneTree.count_contourAddresses : ∀ {t : PlaneTree α} {u : List ℕ},
    u ∈ t.vertices → t.contourAddresses.count u = t.degreeAt u + 1
  | .node a ts, [], _ => by simp [PlaneForest.count_nil_childContourAddresses]
  | .node a ts, 0 :: u, hu => absurd hu (PlaneTree.zero_cons_notMem_vertices _ _)
  | .node a ts, (j + 1) :: u, hu => by
    obtain ⟨s, hs, hu⟩ := PlaneTree.succ_cons_mem_vertices_node.1 hu
    rw [PlaneTree.contourAddresses_node, List.count_cons_of_ne (by simp), Nat.add_comm j,
      PlaneForest.count_cons_childContourAddresses hs hu, Nat.add_comm 1,
      PlaneTree.degreeAt_node_succ_cons, Option.mem_def.1 hs]
    simp
/-- The walk around a forest returns to the root after each tree. -/
private theorem PlaneForest.count_nil_childContourAddresses : ∀ (ts : PlaneForest α) (i : ℕ),
    (PlaneForest.childContourAddresses ts i).count [] = ts.length
  | [], i => by simp
  | t :: ts, i => by
    simp [PlaneForest.count_nil_childContourAddresses ts, List.count_eq_zero]
/-- The walk around a forest visits a vertex of one of its trees once more than its number of
children. -/
private theorem PlaneForest.count_cons_childContourAddresses : ∀ {ts : PlaneForest α} {i j : ℕ}
    {s : PlaneTree α} {u : List ℕ}, s ∈ ts[j]? → u ∈ s.vertices →
      (PlaneForest.childContourAddresses ts i).count ((i + j) :: u) = s.degreeAt u + 1
  | [], i, j, s, u, hs, _ => by simp at hs
  | t :: ts, i, 0, s, u, hs, hu => by
    obtain rfl : t = s := by simpa using hs
    have h0 : (PlaneForest.childContourAddresses ts (i + 1)).count (i :: u) = 0 := by
      rw [List.count_eq_zero, PlaneForest.mem_childContourAddresses]
      rintro (h | h)
      · obtain ⟨k, v, hk, h⟩ := PlaneForest.exists_eq_cons_of_mem_verticesFrom h
        simp only [List.cons.injEq] at h
        omega
      · simp at h
    simp only [PlaneForest.childContourAddresses_cons, Nat.add_zero, List.count_append]
    rw [List.count_cons_of_ne (by simp), h0, List.count_map_of_injective _ _ (by simp),
      PlaneTree.count_contourAddresses hu]
  | t :: ts, i, j + 1, s, u, hs, hu => by
    have h0 : (t.contourAddresses.map (i :: ·)).count ((i + 1 + j) :: u) = 0 := by
      simp only [List.count_eq_zero, List.mem_map, List.cons.injEq, not_exists, not_and]
      omega
    rw [PlaneForest.childContourAddresses_cons, List.count_append,
      show i + (j + 1) = i + 1 + j by omega, h0, List.count_cons_of_ne (by simp), Nat.zero_add]
    exact PlaneForest.count_cons_childContourAddresses (by simpa using hs) hu
end

/-! ### The address visited at a given step -/

namespace PlaneTree

/-- The address visited by the depth-first walk around a plane tree at the step `i`, and the root
`[]` after the end of the walk. -/
def contourAddr (t : PlaneTree α) (i : ℕ) : List ℕ := t.contourAddresses.getD i []

/-- The address at the step `i` is the entry `i` of the list of addresses, with default `[]`. -/
theorem contourAddr_def (t : PlaneTree α) (i : ℕ) :
    t.contourAddr i = t.contourAddresses.getD i [] := (rfl)

/-- During the walk, the address at the step `i` is the entry `i` of the list of addresses. -/
theorem contourAddr_eq_getElem (t : PlaneTree α) {i : ℕ} (hi : i < t.contourAddresses.length) :
    t.contourAddr i = t.contourAddresses[i] :=
  List.getD_eq_getElem _ _ hi

/-- The walk starts at the root. -/
@[simp] theorem contourAddr_zero (t : PlaneTree α) : t.contourAddr 0 = [] := by
  cases t
  simp [contourAddr_def]

/-- The walk is at the root from the step `2 * (t.size - 1)` on, where it ends. -/
theorem contourAddr_eq_nil_of_le (t : PlaneTree α) {i : ℕ} (hi : 2 * (t.size - 1) ≤ i) :
    t.contourAddr i = [] := by
  have hlen := t.length_contourAddresses
  have hpos := t.size_pos
  rcases (show t.contourAddresses.length - 1 ≤ i by omega).eq_or_lt with rfl | hlt
  · have := t.getLast?_contourAddresses
    rw [List.getLast?_eq_getElem?] at this
    rw [contourAddr_def, List.getD_eq_getElem?_getD, this, Option.getD_some]
  · exact List.getD_eq_default _ _ (by omega)

/-- The walk around the tree with one vertex stays at the root. -/
@[simp] theorem contourAddr_leaf (a : α) (i : ℕ) : (leaf a).contourAddr i = [] :=
  contourAddr_eq_nil_of_le _ (by simp)

/-- The walk stays on the vertices of the tree. -/
@[simp] theorem contourAddr_mem_vertices (t : PlaneTree α) (i : ℕ) :
    t.contourAddr i ∈ t.vertices := by
  rcases List.getD_mem_or_eq_default t.contourAddresses i [] with h | h
  · exact mem_contourAddresses.1 h
  · rw [contourAddr_def, h]
    exact nil_mem_vertices t

/-- The depth of the walk is the contour. -/
theorem length_contourAddr (t : PlaneTree α) (i : ℕ) :
    (t.contourAddr i).length = t.contour.getD i 0 := by
  rw [← map_length_contourAddresses, contourAddr_def]
  exact (List.getD_map t.contourAddresses [] List.length).symm

/-- The first visit of `u` is at the step `0` iff `u` is the root. -/
@[simp] theorem idxOf_contourAddresses_eq_zero_iff {t : PlaneTree α} {u : List ℕ} :
    t.contourAddresses.idxOf u = 0 ↔ u = [] := by
  cases t
  cases u <;> simp

/-- At the first visit of a vertex, the walk is at this vertex. -/
theorem contourAddr_idxOf {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    t.contourAddr (t.contourAddresses.idxOf u) = u := by
  rw [contourAddr_eq_getElem _ (List.idxOf_lt_length_of_mem (mem_contourAddresses.2 hu)),
    List.getElem_idxOf]

/-- Each step of the walk goes from a vertex to one of its children or to its parent. -/
theorem contourAddr_add_one (t : PlaneTree α) {i : ℕ} (hi : i < 2 * (t.size - 1)) :
    (∃ j, t.contourAddr (i + 1) = t.contourAddr i ++ [j]) ∨
      ∃ j, t.contourAddr i = t.contourAddr (i + 1) ++ [j] := by
  have hlen := t.length_contourAddresses
  rw [contourAddr_eq_getElem _ (by omega), contourAddr_eq_getElem _ (by omega)]
  exact List.isChain_iff_getElem.1 t.isChain_contourAddresses i (by omega)

/-- Each step of the walk changes the depth by one. -/
theorem length_contourAddr_add_one (t : PlaneTree α) {i : ℕ} (hi : i < 2 * (t.size - 1)) :
    (t.contourAddr (i + 1)).length = (t.contourAddr i).length + 1 ∨
      (t.contourAddr i).length = (t.contourAddr (i + 1)).length + 1 := by
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := t.contourAddr_add_one hi <;> simp [hj]

/-- The walk moves at each step. -/
theorem contourAddr_ne_contourAddr_add_one (t : PlaneTree α) {i : ℕ}
    (hi : i < 2 * (t.size - 1)) : t.contourAddr i ≠ t.contourAddr (i + 1) := by
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := t.contourAddr_add_one hi <;> simp [hj]

/-- The walk around a tree with `n` edges visits the addresses `t.contourAddr i` for `i ≤ 2 * n`. -/
theorem ofFn_contourAddr {t : PlaneTree α} {n : ℕ} (ht : t.size = n + 1) :
    (List.ofFn fun i : Fin (2 * n + 1) ↦ t.contourAddr i) = t.contourAddresses := by
  have hlen := t.length_contourAddresses
  refine List.ext_getElem (by rw [List.length_ofFn]; omega) fun k _ hk ↦ ?_
  rw [List.getElem_ofFn, contourAddr_eq_getElem]

/-- The walk around a tree with `n` edges is closed: read cyclically, its last step ends where its
first step starts. -/
theorem contourAddr_finRotate {t : PlaneTree α} {n : ℕ} (ht : t.size = n + 1) (i : Fin (2 * n)) :
    t.contourAddr (finRotate (2 * n) i) = t.contourAddr (i + 1) := by
  rw [Fin.coe_finRotate_eq_ite]
  split_ifs with h
  · rw [contourAddr_zero, t.contourAddr_eq_nil_of_le (by omega)]
  · rfl

/-- The steps of the walk around a tree with at least one edge start at all the vertices. -/
theorem range_contourAddr {t : PlaneTree α} {n : ℕ} (ht : t.size = n + 1) (hn : n ≠ 0) :
    (Set.range fun i : Fin (2 * n) ↦ t.contourAddr i) = {u | u ∈ t.vertices} := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    exact contourAddr_mem_vertices t i
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_contourAddresses.2 hu)
    rw [← contourAddr_eq_getElem t hk]
    rcases Nat.lt_or_ge k (2 * n) with hk' | hk'
    · exact ⟨⟨k, hk'⟩, rfl⟩
    · exact ⟨⟨0, by omega⟩, by rw [t.contourAddr_eq_nil_of_le (i := k) (by omega)]; simp⟩

/-- **The steps that leave a vertex.** The steps of the walk that start at a vertex `u` are as many
as the neighbours of `u`: its children, and its parent when `u` is not the root. -/
theorem card_filter_contourAddr_eq {t : PlaneTree α} {n : ℕ} (ht : t.size = n + 1) {u : List ℕ}
    (hu : u ∈ t.vertices) : Finset.card {i : Fin (2 * n) | t.contourAddr i = u} =
      t.degreeAt u + if u = [] then 0 else 1 := by
  have hcount := count_contourAddresses hu
  rw [← ofFn_contourAddr ht, List.ofFn_succ', List.concat_eq_append, List.count_append,
    List.count_singleton, List.count_eq_countP, List.countP_ofFn] at hcount
  simp only [Fin.val_castSucc, Fin.val_last, t.contourAddr_eq_nil_of_le (i := 2 * n) (by omega),
    beq_iff_eq, eq_comm (a := ([] : List ℕ))] at hcount
  split_ifs at hcount ⊢ <;> omega

end PlaneTree

/-! ### First visits -/

namespace PlaneForest

/-- The vertices of the first tree are first visited during the walk around it. -/
private theorem idxOf_childContourAddresses_cons_of_mem {t : PlaneTree α} {ts : PlaneForest α}
    {i : ℕ} {u : List ℕ} (hu : u ∈ t.vertices) :
    (childContourAddresses (t :: ts) i).idxOf (i :: u) = t.contourAddresses.idxOf u := by
  rw [childContourAddresses_cons, List.idxOf_append_of_mem (by simpa using hu),
    List.idxOf_map_cons_cons]

/-- The vertices of the later trees are first visited after the walk around the first tree and the
return to the root. -/
private theorem idxOf_childContourAddresses_cons_of_mem_tail {t : PlaneTree α}
    {ts : PlaneForest α} {i : ℕ} {u : List ℕ} (hu : u ∈ verticesFrom ts (i + 1)) :
    (childContourAddresses (t :: ts) i).idxOf u =
      2 * t.size + (childContourAddresses ts (i + 1)).idxOf u := by
  obtain ⟨k, w, (hk : i < k), rfl⟩ := exists_eq_cons_of_mem_verticesFrom hu
  have ht := t.size_pos
  rw [childContourAddresses_cons, List.idxOf_append_of_notMem (by simp [hk.ne]),
    List.idxOf_cons_ne _ (by simp), List.length_map, PlaneTree.length_contourAddresses]
  omega

end PlaneForest

mutual
/-- **First visits of the depth-first walk**: a vertex `u` which has index `i` in depth-first
order is first visited at the step `2 * i - u.length`. -/
theorem PlaneTree.idxOf_contourAddresses_add_length : ∀ {t : PlaneTree α} {u : List ℕ},
    u ∈ t.vertices → t.contourAddresses.idxOf u + u.length = 2 * t.vertices.idxOf u
  | .node a ts, [], _ => by simp
  | .node a ts, j :: u, hu => by
    have hu' : j :: u ∈ PlaneForest.verticesFrom ts 1 := by simpa using hu
    have := PlaneForest.idxOf_childContourAddresses_add_length hu'
    rw [PlaneTree.contourAddresses_node, PlaneTree.vertices_node, List.idxOf_cons_ne _ (by simp),
      List.idxOf_cons_ne _ (by simp)]
    omega
/-- First visits after the start of the walk at the root: the walk around a forest whose trees
hang from the root is one step ahead. -/
private theorem PlaneForest.idxOf_childContourAddresses_add_length :
    ∀ {ts : PlaneForest α} {i : ℕ} {u : List ℕ}, u ∈ PlaneForest.verticesFrom ts i →
      (PlaneForest.childContourAddresses ts i).idxOf u + u.length =
        2 * (PlaneForest.verticesFrom ts i).idxOf u + 1
  | [], i, u, hu => by simp at hu
  | t :: ts, i, u, hu => by
    rw [PlaneForest.verticesFrom_cons, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩ | hu
    · have := PlaneTree.idxOf_contourAddresses_add_length hv
      rw [PlaneForest.idxOf_childContourAddresses_cons_of_mem hv, PlaneForest.verticesFrom_cons,
        List.idxOf_append_of_mem (by simpa using hv),
        List.idxOf_map_cons_cons, List.length_cons]
      omega
    · have := PlaneForest.idxOf_childContourAddresses_add_length hu
      have hnot : u ∉ t.vertices.map (i :: ·) := by
        obtain ⟨k, w, (hk : i < k), rfl⟩ := PlaneForest.exists_eq_cons_of_mem_verticesFrom hu
        simp [hk.ne]
      rw [PlaneForest.idxOf_childContourAddresses_cons_of_mem_tail hu,
        PlaneForest.verticesFrom_cons,
        List.idxOf_append_of_notMem hnot, List.length_map, PlaneTree.length_vertices]
      omega
end

namespace PlaneTree

/-- **First visits of the depth-first walk**, by index: the `i`-th vertex in depth-first order is
first visited at the step `2 * i - H_i`, with `H` the height function. -/
theorem idxOf_contourAddresses_getD_vertices (t : PlaneTree α) {i : ℕ} (hi : i < t.size) :
    t.contourAddresses.idxOf (t.vertices.getD i []) = 2 * i - t.heights.getD i 0 := by
  have hi' : i < t.vertices.length := by rwa [length_vertices]
  have h := idxOf_contourAddresses_add_length (List.getElem_mem hi')
  rw [t.nodup_vertices.idxOf_getElem] at h
  simp only [heights_eq_map_length_vertices, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
  omega

/-- A vertex other than the root is first visited from its parent. The statement also holds for the
root `[]`, since the walk starts there and `[].dropLast = []`. -/
theorem contourAddr_idxOf_sub_one {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    t.contourAddr (t.contourAddresses.idxOf u - 1) = u.dropLast := by
  rcases eq_or_ne u [] with rfl | hne
  · rw [idxOf_contourAddresses_eq_zero_iff.2 rfl, contourAddr_zero, List.dropLast_nil]
  have hlt := List.idxOf_lt_length_of_mem (mem_contourAddresses.2 hu)
  have hlen := t.length_contourAddresses
  have hpos := (idxOf_contourAddresses_eq_zero_iff (t := t)).not.2 hne
  have hstep := t.contourAddr_add_one (i := t.contourAddresses.idxOf u - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega), contourAddr_idxOf hu] at hstep
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := hstep
  · exact (congrArg List.dropLast hj).trans List.dropLast_concat |>.symm
  · -- A child of `u` comes after `u` in depth-first order, so it is first visited after `u`.
    exfalso
    have hv : u ++ [j] ∈ t.vertices := hj ▸ contourAddr_mem_vertices t _
    have hle : t.contourAddresses.idxOf (u ++ [j]) ≤ t.contourAddresses.idxOf u - 1 := by
      rw [← hj, contourAddr_eq_getElem _ (by omega)]
      exact List.idxOf_getElem_le _
    have h₁ := idxOf_contourAddresses_add_length hu
    have h₂ := idxOf_contourAddresses_add_length hv
    have : t.vertices.idxOf u < t.vertices.idxOf (u ++ [j]) :=
      t.pairwise_lt_vertices.idxOf_lt_idxOf hu (by simp)
        (List.lt_append_of_ne_nil u (by simp)).not_gt
    rw [List.length_append, List.length_singleton] at h₂
    omega

/-- At some step, the walk goes from a vertex other than the root to its parent. -/
theorem exists_contourAddr_eq_and_contourAddr_add_one_eq_dropLast {t : PlaneTree α} {u : List ℕ}
    (hu : u ∈ t.vertices) (hne : u ≠ []) :
    ∃ i < 2 * (t.size - 1), t.contourAddr i = u ∧ t.contourAddr (i + 1) = u.dropLast := by
  have hlt := List.idxOf_lt_length_of_mem (mem_contourAddresses.2 hu)
  have hlen := t.length_contourAddresses
  -- At some step the walk leaves the subtree at `u`, since it visits `u` and ends at the root.
  obtain ⟨i, hi, hui, hui'⟩ : ∃ i < 2 * (t.size - 1),
      u <+: t.contourAddr i ∧ ¬ u <+: t.contourAddr (i + 1) := by
    by_contra! h
    have hend : ∀ i, t.contourAddresses.idxOf u ≤ i → i ≤ 2 * (t.size - 1) →
        u <+: t.contourAddr i := by
      refine fun i hi ↦ Nat.le_induction (fun _ ↦ by rw [contourAddr_idxOf hu])
        (fun k _ ih hk ↦ h k hk (ih (by omega))) i hi
    simpa [t.contourAddr_eq_nil_of_le le_rfl, hne] using hend _ (by omega) le_rfl
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := t.contourAddr_add_one hi
  · exact absurd (hj ▸ hui.trans (List.prefix_append _ _)) hui'
  · rw [hj, List.prefix_concat_iff] at hui
    have hu' := hui.resolve_right hui'
    exact ⟨i, hi, hj.trans hu'.symm, by rw [hu', List.dropLast_concat]⟩

/-- At some step, the walk goes to a vertex other than the root from its parent. -/
theorem exists_contourAddr_eq_dropLast_and_contourAddr_add_one_eq {t : PlaneTree α} {u : List ℕ}
    (hu : u ∈ t.vertices) (hne : u ≠ []) :
    ∃ i < 2 * (t.size - 1), t.contourAddr i = u.dropLast ∧ t.contourAddr (i + 1) = u := by
  have hlt := List.idxOf_lt_length_of_mem (mem_contourAddresses.2 hu)
  have hlen := t.length_contourAddresses
  have hpos := (idxOf_contourAddresses_eq_zero_iff (t := t)).not.2 hne
  refine ⟨t.contourAddresses.idxOf u - 1, by omega, contourAddr_idxOf_sub_one hu, ?_⟩
  rw [Nat.sub_add_cancel (by omega), contourAddr_idxOf hu]

/-- **Each step of the walk is also made in the opposite direction.** -/
theorem exists_contourAddr_eq_and_contourAddr_add_one_eq (t : PlaneTree α) {i : ℕ}
    (hi : i < 2 * (t.size - 1)) : ∃ j < 2 * (t.size - 1),
      t.contourAddr j = t.contourAddr (i + 1) ∧ t.contourAddr (j + 1) = t.contourAddr i := by
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := t.contourAddr_add_one hi
  · obtain ⟨j, hj, h₁, h₂⟩ := exists_contourAddr_eq_and_contourAddr_add_one_eq_dropLast
      (contourAddr_mem_vertices t (i + 1)) (by simp [hk])
    exact ⟨j, hj, h₁, by rw [h₂, hk, List.dropLast_concat]⟩
  · obtain ⟨j, hj, h₁, h₂⟩ := exists_contourAddr_eq_dropLast_and_contourAddr_add_one_eq
      (contourAddr_mem_vertices t i) (by simp [hk])
    exact ⟨j, hj, by rw [h₁, hk, List.dropLast_concat], h₂⟩

/-- At the first visit of a vertex the contour is at the depth of that vertex. -/
theorem contour_getD_idxOf {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    t.contour.getD (t.contourAddresses.idxOf u) 0 = u.length := by
  have hlt := List.idxOf_lt_length_of_mem (mem_contourAddresses.2 hu)
  simp [← map_length_contourAddresses, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

/-- **The height function is read on the contour** at the first visits: at the step `2 * i - H_i`
the contour equals `H_i`. -/
theorem contour_getD_two_mul_sub (t : PlaneTree α) {i : ℕ} (hi : i < t.size) :
    t.contour.getD (2 * i - t.heights.getD i 0) 0 = t.heights.getD i 0 := by
  have hi' : i < t.vertices.length := by rwa [length_vertices]
  have hmem : t.vertices.getD i [] ∈ t.vertices := by
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  rw [← idxOf_contourAddresses_getD_vertices t hi, contour_getD_idxOf hmem,
    heights_eq_map_length_vertices]
  exact (List.getD_map t.vertices [] List.length).symm

end PlaneTree

/-! ### The most recent common ancestor -/

/-- The depths visited by the walk around a nonempty forest: those of the first tree raised by one,
then the return to the root, then those of the other trees. -/
private theorem PlaneForest.map_length_childContourAddresses_cons (t : PlaneTree α)
    (ts : PlaneForest α) (i : ℕ) :
    (childContourAddresses (t :: ts) i).map List.length =
      (t.contour.map Nat.succ ++ [0]) ++ (childContourAddresses ts (i + 1)).map List.length := by
  simp [map_length_childContourAddresses, -childContourAddresses_cons]

mutual
/-- **The minimum of the contour between two first visits is the depth of the most recent common
ancestor**: for two vertices `u ≤ v` in depth-first order, the least value of the contour between
their first visits is the length of the longest common prefix of `u` and `v`. -/
theorem PlaneTree.isLeast_contour_Icc_idxOf : ∀ {t : PlaneTree α} {u v : List ℕ},
    u ∈ t.vertices → v ∈ t.vertices → u ≤ v →
      IsLeast ((t.contour.getD · 0) ''
        Set.Icc (t.contourAddresses.idxOf u) (t.contourAddresses.idxOf v))
        (u.commonPrefixLength v)
  | .node a ts, [], v, _, _, _ => by
    exact ⟨⟨0, by simp⟩, fun _ _ ↦ by simp⟩
  | .node a ts, i :: u, [], _, _, h => absurd h (not_le.2 .nil)
  | .node a ts, i :: u, j :: v, hu, hv, h => by
    have hu' : i :: u ∈ PlaneForest.verticesFrom ts 1 := by simpa using hu
    have hv' : j :: v ∈ PlaneForest.verticesFrom ts 1 := by simpa using hv
    have hidx (k : ℕ) (w : List ℕ) : (PlaneTree.node a ts).contourAddresses.idxOf (k :: w) =
        (PlaneForest.childContourAddresses ts 1).idxOf (k :: w) + 1 := by
      simp
    -- The contour is the depth of the root followed by the depths visited around the forest.
    have hcontour : (PlaneTree.node a ts).contour =
        0 :: (PlaneForest.childContourAddresses ts 1).map List.length := by
      simp
    rw [hidx, hidx, hcontour, List.image_getD_cons_Icc]
    exact PlaneForest.isLeast_childContourAddresses hu' hv' h
/-- The minimum of the contour between the first visits of two vertices of the forest that hangs
from the root. -/
private theorem PlaneForest.isLeast_childContourAddresses :
    ∀ {ts : PlaneForest α} {i : ℕ} {u v : List ℕ}, u ∈ PlaneForest.verticesFrom ts i →
      v ∈ PlaneForest.verticesFrom ts i → u ≤ v →
      IsLeast ((((PlaneForest.childContourAddresses ts i).map List.length).getD · 0) ''
        Set.Icc ((PlaneForest.childContourAddresses ts i).idxOf u)
          ((PlaneForest.childContourAddresses ts i).idxOf v))
        (u.commonPrefixLength v)
  | [], i, u, v, hu, _, _ => by simp at hu
  | t :: ts, i, u, v, hu, hv, h => by
    have hsize := t.size_pos
    have hlen : (t.contour.map Nat.succ ++ [0]).length = 2 * t.size := by
      rw [List.length_append, List.length_map, PlaneTree.length_contour, List.length_singleton]
      omega
    rw [PlaneForest.verticesFrom_cons, List.mem_append, List.mem_map] at hu hv
    rw [PlaneForest.map_length_childContourAddresses_cons]
    rcases hu with ⟨u, hu, rfl⟩ | hu <;> rcases hv with ⟨v, hv, rfl⟩ | hv
    · -- Both vertices are in `t`.
      have hlt : ∀ k ∈ Set.Icc (t.contourAddresses.idxOf u) (t.contourAddresses.idxOf v),
          k < t.contour.length := fun k hk ↦ hk.2.trans_lt <| by
        simpa using List.idxOf_lt_length_of_mem (PlaneTree.mem_contourAddresses.2 hv)
      -- On the walk around `t`, the contour is the contour of `t` raised by one.
      have himage := List.image_getD_append_left (l₁ := t.contour.map Nat.succ)
        (by simpa only [List.length_map] using hlt)
        ([0] ++ (PlaneForest.childContourAddresses ts (i + 1)).map List.length) 0
      rw [List.image_getD_map hlt Nat.succ 0 0, ← List.append_assoc] at himage
      simp only [PlaneForest.idxOf_childContourAddresses_cons_of_mem hu,
        PlaneForest.idxOf_childContourAddresses_cons_of_mem hv,
        List.commonPrefixLength_cons_cons, ite_true]
      rw [himage]
      exact Monotone.map_isLeast (fun _ _ ↦ Nat.succ_le_succ)
        (PlaneTree.isLeast_contour_Icc_idxOf hu hv
          (not_lt.1 fun hlt ↦ h.not_gt (.cons hlt)))
    · -- The walk returns to the root between the two visits, after the walk around `t`.
      have hlt := List.idxOf_lt_length_of_mem (PlaneTree.mem_contourAddresses.2 hu)
      rw [PlaneTree.length_contourAddresses] at hlt
      rw [PlaneForest.idxOf_childContourAddresses_cons_of_mem hu,
        PlaneForest.idxOf_childContourAddresses_cons_of_mem_tail hv]
      obtain ⟨k, w, (hk : i < k), rfl⟩ := PlaneForest.exists_eq_cons_of_mem_verticesFrom hv
      rw [List.commonPrefixLength_cons_cons, ite_eq_right hk.ne]
      refine ⟨⟨2 * t.size - 1, ⟨by omega, by omega⟩, ?_⟩, fun _ _ ↦ Nat.zero_le _⟩
      simp [List.getD_eq_getElem?_getD]
    · -- The vertices of `t` come first in depth-first order.
      obtain ⟨k, w, (hk : i < k), rfl⟩ := PlaneForest.exists_eq_cons_of_mem_verticesFrom hu
      exact absurd h (not_le.2 (.rel hk))
    · -- Both vertices are in later trees.
      rw [PlaneForest.idxOf_childContourAddresses_cons_of_mem_tail hu,
        PlaneForest.idxOf_childContourAddresses_cons_of_mem_tail hv, ← hlen,
        List.image_getD_append_right_Icc]
      exact PlaneForest.isLeast_childContourAddresses hu hv h
end

/-- **The minimum of the contour between two first visits is the depth of the most recent common
ancestor**, by index: for `i ≤ j`, the least value of the contour between the steps `2 * i - H_i`
and `2 * j - H_j` is the length of the longest common prefix of the addresses of the `i`-th and
the `j`-th vertices in depth-first order. -/
theorem PlaneTree.isLeast_contour_commonAncestor (t : PlaneTree α) {i j : ℕ} (hij : i ≤ j)
    (hj : j < t.size) :
    IsLeast ((t.contour.getD · 0) ''
        Set.Icc (2 * i - t.heights.getD i 0) (2 * j - t.heights.getD j 0))
      ((t.vertices.getD i []).commonPrefixLength (t.vertices.getD j [])) := by
  have hj' : j < t.vertices.length := by rwa [length_vertices]
  have hi' := hij.trans_lt hj'
  rw [← idxOf_contourAddresses_getD_vertices t (hij.trans_lt hj),
    ← idxOf_contourAddresses_getD_vertices t hj, List.getD_eq_getElem _ _ hi',
    List.getD_eq_getElem _ _ hj']
  refine isLeast_contour_Icc_idxOf (List.getElem_mem hi') (List.getElem_mem hj') ?_
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 t.pairwise_lt_vertices i j hi' hj' hlt).le

end TauCeti
