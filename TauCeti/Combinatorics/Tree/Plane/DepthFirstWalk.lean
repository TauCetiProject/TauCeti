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
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Defs
import TauCeti.Combinatorics.Tree.Plane.ForestContour
import TauCeti.Data.List.FindIdx
import TauCeti.Data.List.GetD
import TauCeti.Data.List.GetD.Map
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
  also made in the opposite direction. `TauCeti.PlaneTree.exists_sym2_contourAddr_eq`: each step
  crosses the edge between a vertex and its parent.
* `TauCeti.PlaneTree.idxOf_contourAddresses_add_length`: if a vertex `u` has index `i` in
  depth-first order, the walk first visits it at the step `2 * i - u.length`.
  `TauCeti.PlaneTree.idxOf_contourAddresses_getD_vertices` and
  `TauCeti.PlaneTree.contour_getD_two_mul_sub` state this with the height function `H`: the first
  visit of the `i`-th vertex is at the step `2 * i - H_i`, where the contour equals `H_i`.
* `TauCeti.PlaneTree.even_length_contourAddr_iff`: during the walk, the depth has the parity of the
  number of steps.
* `TauCeti.PlaneTree.isLeast_contour_Icc`: between two steps at which the walk visits `u` and `v`,
  the least value of the contour is the length of the longest common prefix of `u` and `v`, which
  is the depth of their most recent common ancestor.
  `TauCeti.PlaneTree.isLeast_contour_Icc_idxOf` states it for the first visits of `u ≤ v`, and
  `TauCeti.PlaneTree.isLeast_contour_commonAncestor` states it for the `i`-th and the `j`-th
  vertices.
* `TauCeti.PlaneTree.contourAddr_add_two_of_child` and
  `TauCeti.PlaneTree.contourAddr_add_two_of_parent`: after a step to a child, the walk goes to the
  first child of that child, or back if it is a leaf; after a step to a parent, it goes to the next
  child of that parent, or to the parent's own parent, and it stays at the root when it has ended.

So the distance `|u| + |v| - 2 * |u ∧ v|` between two vertices of the tree, with `u ∧ v` their
longest common prefix, is read on the contour at and between any two visits of these vertices.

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

/-- Numbering the trees of a forest from `i + 1` instead of `i` adds `1` to the first letter of
each nonroot address visited by the walk. -/
theorem childContourAddresses_add_one (ts : PlaneForest α) (i : ℕ) :
    childContourAddresses ts (i + 1) =
      (childContourAddresses ts i).map (List.modifyHead (· + 1)) := by
  induction ts generalizing i with
  | nil => simp
  | cons t ts ih => simp [ih (i + 1), Function.comp_def]

end PlaneForest

namespace PlaneTree

@[simp] theorem contourAddresses_node (a : α) (ts : PlaneForest α) :
    (node a ts).contourAddresses = [] :: PlaneForest.childContourAddresses ts 1 := by
  rw [contourAddresses]

/-- The walk around `node a (t :: ts)` starts at the root, goes around the first child `t`, and then
goes around `node a ts`, whose children are numbered from `2` instead of `1`. -/
theorem contourAddresses_node_cons (a : α) (t : PlaneTree α) (ts : PlaneForest α) :
    (node a (t :: ts)).contourAddresses = [] :: t.contourAddresses.map (1 :: ·) ++
      (node a ts).contourAddresses.map (List.modifyHead (· + 1)) := by
  simp [PlaneForest.childContourAddresses_add_one ts 1]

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

/-- Each step of the walk crosses the edge between a vertex `u` and its parent `u.dropLast`, in one
of the two directions. After its last step the walk stays at the root, and `u = []`. -/
theorem exists_sym2_contourAddr_eq (t : PlaneTree α) (i : ℕ) :
    ∃ u ∈ t.vertices, s(t.contourAddr i, t.contourAddr (i + 1)) = s(u, u.dropLast) := by
  rcases lt_or_ge i (2 * (t.size - 1)) with hi | hi
  · obtain ⟨j, hj⟩ | ⟨j, hj⟩ := t.contourAddr_add_one hi
    · exact ⟨_, t.contourAddr_mem_vertices (i + 1), by simp [hj, Sym2.eq_swap]⟩
    · exact ⟨_, t.contourAddr_mem_vertices i, by simp [hj]⟩
  · exact ⟨[], t.nil_mem_vertices,
      by simp [t.contourAddr_eq_nil_of_le hi, t.contourAddr_eq_nil_of_le (Nat.le_succ_of_le hi)]⟩

/-- The walk moves at each step. -/
theorem contourAddr_ne_contourAddr_add_one (t : PlaneTree α) {i : ℕ}
    (hi : i < 2 * (t.size - 1)) : t.contourAddr i ≠ t.contourAddr (i + 1) := by
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := t.contourAddr_add_one hi <;> simp [hj]

/-- During the walk, the depth has the parity of the number of steps. The bound is needed: after its
end, the walk stays at the root, also at odd steps. -/
theorem even_length_contourAddr_iff (t : PlaneTree α) {i : ℕ} (hi : i ≤ 2 * (t.size - 1)) :
    Even (t.contourAddr i).length ↔ Even i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.even_add_one, ← ih (by omega)]
    rcases t.length_contourAddr_add_one (i := i) (by omega) with h | h <;> rw [h] <;>
      simp [Nat.even_add_one]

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

/-- At each step the walk is at a vertex; steps after the end of the walk are read as visits of the
root. -/
theorem contourAddresses_getD_mem_vertices (t : PlaneTree α) (k : ℕ) :
    t.contourAddresses.getD k [] ∈ t.vertices := by
  rcases List.getD_mem_or_eq_default t.contourAddresses k [] with h | h
  · exact mem_contourAddresses.1 h
  · rw [h]
    exact t.nil_mem_vertices

/-- Every vertex is visited by the last step `2 * (n - 1)` of the walk around a tree with `n`
vertices. -/
theorem idxOf_contourAddresses_le {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    t.contourAddresses.idxOf u ≤ 2 * (t.size - 1) := by
  have := List.idxOf_lt_length_of_mem (mem_contourAddresses.2 hu)
  rw [length_contourAddresses] at this
  omega

/-- At each step the contour is the depth of the vertex visited by the walk; steps after the
end of the walk are read as visits of the root. -/
theorem contour_getD (t : PlaneTree α) (k : ℕ) :
    t.contour.getD k 0 = (t.contourAddresses.getD k []).length := by
  rw [← map_length_contourAddresses]
  exact List.getD_map t.contourAddresses [] List.length

/-- From its last step `2 * (n - 1)` on, the walk around a tree with `n` vertices is at the root;
steps after the end of the walk are read as visits of the root. -/
theorem contourAddresses_getD_of_le {t : PlaneTree α} {k : ℕ} (hk : 2 * (t.size - 1) ≤ k) :
    t.contourAddresses.getD k [] = [] := by
  rw [← List.length_eq_zero_iff, ← contour_getD, contour_getD_of_le hk]

/-- At the first visit of a vertex the walk is at that vertex. -/
theorem contourAddresses_getD_idxOf {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) :
    t.contourAddresses.getD (t.contourAddresses.idxOf u) [] = u := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem (mem_contourAddresses.2 hu)),
    List.getElem_idxOf]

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
  rw [contour_getD, contourAddresses_getD_idxOf hu]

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

/-- Vertices that come later in depth-first order are first visited later. If `v` is not a vertex,
its first visit is read as the end of the walk. -/
theorem idxOf_contourAddresses_le_idxOf {t : PlaneTree α} {u v : List ℕ} (hu : u ∈ t.vertices)
    (h : u ≤ v) : t.contourAddresses.idxOf u ≤ t.contourAddresses.idxOf v := by
  by_cases hv : v ∈ t.vertices
  · have hidx : t.vertices.idxOf u ≤ t.vertices.idxOf v := by
      refine not_lt.1 fun hlt ↦ h.not_gt ?_
      simpa using List.pairwise_iff_getElem.1 t.pairwise_lt_vertices _ _
        (List.idxOf_lt_length_of_mem hv) (List.idxOf_lt_length_of_mem hu) hlt
    -- The first visits of the vertices, listed in depth-first order, are at increasing steps.
    have hmono := (strictMono_firstVisit fun j ↦ t.degrees.getD j 0).monotone hidx
    have hvisit {w : List ℕ} (hw : w ∈ t.vertices) : t.contourAddresses.idxOf w =
        firstVisit (fun j ↦ t.degrees.getD j 0) (t.vertices.idxOf w) := by
      have hlt := List.idxOf_lt_length_of_mem hw
      have hlt' : t.vertices.idxOf w < t.size := by rwa [← length_vertices]
      rw [firstVisit_def, forestHeight_degrees t hlt',
        ← idxOf_contourAddresses_getD_vertices t hlt', List.getD_eq_getElem _ _ hlt,
        List.getElem_idxOf]
    rwa [hvisit hu, hvisit hv]
  · rw [List.idxOf_of_notMem (mt mem_contourAddresses.1 hv)]
    exact List.idxOf_le_length

end PlaneTree

/-! ### The most recent common ancestor -/

/-- An entry of a mapped block of addresses followed by a tail list is the mapped entry of the
block at the same index. -/
private theorem PlaneTree.getD_map_append {t : PlaneTree α} {i : ℕ} {R : List (List ℕ)} {l : ℕ}
    (hl : l < t.contourAddresses.length) :
    (t.contourAddresses.map (i :: ·) ++ R).getD l [] = i :: t.contourAddresses.getD l [] := by
  rw [List.getD_append _ _ _ _ (by simpa using hl), List.getD_map_of_lt hl (i :: ·) [] []]

/-- A vertex in a tree numbered `i` and a vertex visited by the walk around trees numbered from
`i + 1` have the root as most recent common ancestor. -/
private theorem PlaneForest.commonPrefixLength_cons_getD_childContourAddresses
    (ts : PlaneForest α) (i : ℕ) (u : List ℕ) (k : ℕ) :
    (i :: u).commonPrefixLength (([] :: childContourAddresses ts (i + 1)).getD k []) = 0 := by
  rcases List.getD_mem_or_eq_default ([] :: childContourAddresses ts (i + 1)) k [] with h | h
  · rw [List.mem_cons, mem_childContourAddresses] at h
    rcases h with h | h | h
    · rw [h, List.commonPrefixLength_nil_right]
    · obtain ⟨l, v, hl, h⟩ := exists_eq_cons_of_mem_verticesFrom h
      rw [h, List.commonPrefixLength_cons_cons, ite_eq_right (Nat.lt_of_succ_le hl).ne]
    · rw [h.1, List.commonPrefixLength_nil_right]
  · rw [h, List.commonPrefixLength_nil_right]

mutual
/-- The least depth of the vertices visited between two steps of the walk around a tree. -/
private theorem PlaneTree.isLeast_length_contourAddresses : ∀ (t : PlaneTree α) {j k : ℕ}, j ≤ k →
    IsLeast (List.length '' ((t.contourAddresses.getD · []) '' Set.Icc j k))
      ((t.contourAddresses.getD j []).commonPrefixLength (t.contourAddresses.getD k []))
  | .node a ts, j, k, hjk => by
    rw [PlaneTree.contourAddresses_node]
    exact PlaneForest.isLeast_length_nil_cons_childContourAddresses ts 1 hjk
/-- The least depth of the vertices visited between two steps of the walk around a tree with
children numbered from `i`. -/
private theorem PlaneForest.isLeast_length_nil_cons_childContourAddresses :
    ∀ (ts : PlaneForest α) (i : ℕ) {j k : ℕ}, j ≤ k →
      IsLeast (List.length ''
          ((([] :: PlaneForest.childContourAddresses ts i).getD · []) '' Set.Icc j k))
        ((([] :: PlaneForest.childContourAddresses ts i).getD j []).commonPrefixLength
          (([] :: PlaneForest.childContourAddresses ts i).getD k []))
  | _, _, 0, k, _ => ⟨⟨[], ⟨0, by simp⟩, by simp⟩, fun _ _ ↦ by simp⟩
  | [], _, j + 1, k + 1, hjk => ⟨⟨[], ⟨j + 1, by simpa using hjk⟩, by simp⟩, fun _ _ ↦ by simp⟩
  | t :: ts, i, j + 1, k + 1, hjk => by
    have hjk' : j ≤ k := Nat.le_of_succ_le_succ hjk
    rw [List.image_getD_cons_Icc, List.getD_cons_succ, List.getD_cons_succ,
      PlaneForest.childContourAddresses_cons]
    set A := t.contourAddresses.map (i :: ·) with hA
    set R := [] :: PlaneForest.childContourAddresses ts (i + 1) with hR
    have hget {l : ℕ} (hl : l < A.length) :
        (A ++ R).getD l [] = i :: t.contourAddresses.getD l [] := by
      rw [hA]
      exact PlaneTree.getD_map_append (by simpa [hA] using hl)
    rcases lt_or_ge k A.length with hk | hk
    · -- Both steps are in the walk around `t`.
      have hlt : ∀ l ∈ Set.Icc j k, l < t.contourAddresses.length := fun l hl ↦
        hl.2.trans_lt (by simpa [hA] using hk)
      -- The addresses visited are those of the walk around `t`, with `i` added in front.
      have himage : ((A ++ R).getD · []) '' Set.Icc j k =
          (i :: ·) '' ((t.contourAddresses.getD · []) '' Set.Icc j k) := by
        rw [List.image_getD_append_left (by simpa [hA] using hlt), hA,
          List.image_getD_map hlt _ [] []]
      rw [himage, hget hk, hget (hjk'.trans_lt hk), List.commonPrefixLength_cons_cons,
        ite_eq_left rfl]
      simpa only [Set.image_image, List.length_cons] using
        Monotone.map_isLeast (fun _ _ ↦ Nat.succ_le_succ)
          (PlaneTree.isLeast_length_contourAddresses t hjk')
    rcases lt_or_ge j A.length with hj | hj
    · -- The walk returns to the root between the two steps, after the walk around `t`.
      rw [hget hj, List.getD_append_right _ _ _ _ hk,
        PlaneForest.commonPrefixLength_cons_getD_childContourAddresses]
      exact ⟨⟨[], ⟨A.length, ⟨hj.le, hk⟩, by simp [hR]⟩, rfl⟩, fun _ _ ↦ Nat.zero_le _⟩
    · -- Both steps come after the walk around `t`.
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [List.image_getD_append_right_Icc, List.getD_append_right _ _ _ _ hj,
        List.getD_append_right _ _ _ _ hk, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      exact PlaneForest.isLeast_length_nil_cons_childContourAddresses ts (i + 1)
        (Nat.le_of_add_le_add_left hjk')
end

namespace PlaneTree

/-- **The minimum of the contour between two steps is the depth of the most recent common
ancestor** of the vertices visited at these steps, which is the length of the longest common prefix
of their addresses. Steps after the end of the walk are read as visits of the root. -/
theorem isLeast_contour_Icc (t : PlaneTree α) {j k : ℕ} (hjk : j ≤ k) :
    IsLeast ((t.contour.getD · 0) '' Set.Icc j k)
      ((t.contourAddresses.getD j []).commonPrefixLength (t.contourAddresses.getD k [])) := by
  simpa only [contour_getD, Set.image_image] using isLeast_length_contourAddresses t hjk

/-- **The minimum of the contour between two first visits is the depth of the most recent common
ancestor**: for two vertices `u ≤ v` in depth-first order, the least value of the contour between
their first visits is the length of the longest common prefix of `u` and `v`. -/
theorem isLeast_contour_Icc_idxOf {t : PlaneTree α} {u v : List ℕ} (hu : u ∈ t.vertices)
    (hv : v ∈ t.vertices) (h : u ≤ v) :
    IsLeast ((t.contour.getD · 0) ''
        Set.Icc (t.contourAddresses.idxOf u) (t.contourAddresses.idxOf v))
      (u.commonPrefixLength v) := by
  simpa only [contourAddresses_getD_idxOf hu, contourAddresses_getD_idxOf hv] using
    t.isLeast_contour_Icc (idxOf_contourAddresses_le_idxOf hu h)

end PlaneTree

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

/-! ### Local steps of the depth-first walk -/

namespace PlaneForest

private theorem childContourAddresses_getD_zero (ts : PlaneForest α) (h : ts ≠ []) (i : ℕ) :
    (childContourAddresses ts i).getD 0 [] = [i] := by
  cases ts with
  | nil => exact absurd rfl h
  | cons t ts =>
    have ht : 0 < t.contourAddresses.length := by
      rw [PlaneTree.length_contourAddresses]; have := t.size_pos; omega
    rw [childContourAddresses_cons, PlaneTree.getD_map_append ht, ← PlaneTree.contourAddr_def,
      PlaneTree.contourAddr_zero]

end PlaneForest

namespace PlaneTree

/-- At step `1` of the walk around a tree with more than one vertex, the walk is at the first
child `[1]` of the root. -/
theorem contourAddr_one_eq_of_one_lt_size (t : PlaneTree α) (h : 1 < t.size) :
    t.contourAddr 1 = [1] := by
  cases t with
  | node a ts =>
    have hts : ts ≠ [] := by rintro rfl; simp at h
    rw [contourAddr_def, contourAddresses_node, List.getD_cons_succ]
    exact PlaneForest.childContourAddresses_getD_zero ts hts 1

end PlaneTree

namespace PlaneForest

private theorem childContourAddresses_getD_one (a : α) (ps ts : PlaneForest α) (j : ℕ)
    (hj : (childContourAddresses ts (ps.length + 1)).getD 0 [] = [j]) :
    (childContourAddresses ts (ps.length + 1)).getD 1 [] =
      if (PlaneTree.node a (ps ++ ts)).degreeAt
          ((childContourAddresses ts (ps.length + 1)).getD 0 []) = 0 then []
        else (childContourAddresses ts (ps.length + 1)).getD 0 [] ++ [1] := by
  cases ts with
  | nil => simp at hj
  | cons t ts =>
    set i := ps.length + 1 with hi
    have h0 : (childContourAddresses (t :: ts) i).getD 0 [] = [i] :=
      childContourAddresses_getD_zero _ (by simp) i
    have hji : j = i := by simpa using (h0.symm.trans hj).symm
    subst hji
    have hget : (ps ++ t :: ts)[ps.length]? = some t := by simp
    rw [h0, show (PlaneTree.node a (ps ++ t :: ts)).degreeAt [i] = t.degreeAt [] by
      rw [hi, PlaneTree.degreeAt_node_succ_cons, hget]; simp, childContourAddresses_cons]
    cases t with
    | node b us =>
      cases us with
      | nil => simp
      | cons v vs =>
        have hsize : 1 < (PlaneTree.node b (v :: vs)).size := by
          have hlt : v.size < (PlaneTree.node b (v :: vs)).size :=
            PlaneTree.size_lt_size_of_mem (by simp)
          have := v.size_pos; omega
        rw [PlaneTree.getD_map_append (t := PlaneTree.node b (v :: vs)) (i := i)
            (R := [] :: childContourAddresses ts (i + 1))
            (by rw [PlaneTree.length_contourAddresses]; omega),
          ← PlaneTree.contourAddr_def,
          PlaneTree.contourAddr_one_eq_of_one_lt_size _ hsize]
        simp [PlaneTree.degreeAt_nil]

end PlaneForest

/-- The rule for three consecutive addresses `x, y, z` of the walk around a tree with numbers of
children `deg`: the first clause gives `z` when `y` is a child of `x`, the second when `x` is a
child of `y`. -/
private def StepOK (deg : List ℕ → ℕ) (x y z : List ℕ) : Prop :=
  (∀ j, y = x ++ [j] → z = if deg y = 0 then x else y ++ [1]) ∧
  (∀ j, x = y ++ [j] → z = if j < deg y then y ++ [j + 1] else y.dropLast)

/-- Any three consecutive entries of `L`, read with default `[]`, satisfy `StepOK deg`. -/
private def WalkRule (deg : List ℕ → ℕ) (L : List (List ℕ)) : Prop :=
  ∀ i, StepOK deg (L.getD i []) (L.getD (i + 1) []) (L.getD (i + 2) [])

private theorem stepOK_append_right {deg : List ℕ → ℕ} {P L : List (List ℕ)}
    (h : WalkRule deg L) {m : ℕ} (hm : P.length ≤ m) :
    StepOK deg ((P ++ L).getD m []) ((P ++ L).getD (m + 1) [])
      ((P ++ L).getD (m + 2) []) := by
  have e : ∀ k, P.length ≤ k → (P ++ L).getD k [] = L.getD (k - P.length) [] :=
    fun k hk ↦ List.getD_append_right _ _ _ _ hk
  have h1 : m + 1 - P.length = m - P.length + 1 := by omega
  have h2 : m + 2 - P.length = m - P.length + 2 := by omega
  rw [e m hm, e (m + 1) (by omega), e (m + 2) (by omega), h1, h2]
  exact h (m - P.length)

/-- The rule at three consecutive entries of the walk around `t`, with `i` added in front. -/
private theorem stepOK_map_block (t : PlaneTree α) (i : ℕ) {deg : List ℕ → ℕ}
    (hdeg : ∀ v, deg (i :: v) = t.degreeAt v)
    (hT : WalkRule t.degreeAt t.contourAddresses) {m : ℕ}
    (hm : m + 2 < t.contourAddresses.length) :
    StepOK deg (i :: t.contourAddresses.getD m []) (i :: t.contourAddresses.getD (m + 1) [])
      (i :: t.contourAddresses.getD (m + 2) []) := by
  have hTstep := hT m
  unfold StepOK at hTstep ⊢
  constructor
  · intro j hstep
    simp only [List.cons_append, List.cons.injEq, true_and] at hstep
    rw [hdeg (t.contourAddresses.getD (m + 1) []), hTstep.1 j hstep]
    split_ifs <;> simp [List.cons_append]
  · intro j hstep
    simp only [List.cons_append, List.cons.injEq, true_and] at hstep
    rw [hdeg (t.contourAddresses.getD (m + 1) []), hTstep.2 j hstep]
    split_ifs with hlt
    · simp [List.cons_append]
    · have hne : t.contourAddresses.getD (m + 1) [] ≠ [] := by
        intro hnil
        have hcontra := t.contourAddr_ne_contourAddr_add_one (i := m + 1) (by
          have := t.length_contourAddresses; omega)
        simp only [PlaneTree.contourAddr_def] at hcontra
        rw [hTstep.2 j hstep] at hcontra
        rw [hnil] at hcontra hlt
        rw [ite_eq_right hlt] at hcontra
        simp at hcontra
      rw [List.dropLast_cons_of_ne_nil hne]

/-- The rule at the last two entries of a mapped block, followed by its separator. -/
private theorem stepOK_map_last (t : PlaneTree α) (i : ℕ) {deg : List ℕ → ℕ}
    (hdeg : ∀ v, deg (i :: v) = t.degreeAt v)
    (hT : WalkRule t.degreeAt t.contourAddresses) {m : ℕ}
    (hm : m + 2 = t.contourAddresses.length) :
    StepOK deg (i :: t.contourAddresses.getD m []) [i] [] := by
  have hy' : t.contourAddresses.getD (m + 1) [] = [] :=
    t.contourAddresses_getD_of_le (by have := t.length_contourAddresses; omega)
  unfold StepOK
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp at hj
  · simp only [List.cons_append, List.cons.injEq, true_and, List.nil_append] at hj
    have hT := (hT m).2 j (by rw [hy']; simpa)
    rw [hy', t.contourAddresses_getD_of_le (by have := t.length_contourAddresses; omega)] at hT
    have hnot : ¬ j < t.degreeAt [] := by
      by_contra hlt; rw [ite_eq_left hlt] at hT; simp at hT
    rw [hdeg [], ite_eq_right hnot]; simp

/-- The rule at the last entry of a mapped block, its separator and the next block. -/
private theorem stepOK_map_cross (i k : ℕ) {deg : List ℕ → ℕ} {L' : List (List ℕ)}
    (hroot : deg [] = i + k)
    (hL'0 : L'.getD 0 [] = if k = 0 then [] else [i + 1]) :
    StepOK deg [i] [] (L'.getD 0 []) := by
  unfold StepOK
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp at hj
  · have hj' : j = i := by simpa using hj.symm
    rw [hj', hroot, hL'0]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]; simp
    · rw [ite_eq_right (Nat.ne_of_gt hk), ite_eq_left (by omega)]; simp

/-- The rule at a separator, at the first two entries of the next block. -/
private theorem stepOK_after_block {deg : List ℕ → ℕ} {L : List (List ℕ)}
    (hL : ∀ j, L.getD 0 [] = [j] →
      L.getD 1 [] = if deg (L.getD 0 []) = 0 then [] else L.getD 0 [] ++ [1]) :
    StepOK deg [] (L.getD 0 []) (L.getD 1 []) := by
  unfold StepOK
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · exact hL j (by simpa using hj)
  · simp at hj

/-- Prefixing a walk by the empty address preserves the walk rule when the first two entries
satisfy the rule at a separator. -/
private theorem walkRule_cons_nil {deg : List ℕ → ℕ} {L : List (List ℕ)}
    (hL : WalkRule deg L)
    (hbound : ∀ j, L.getD 0 [] = [j] →
      L.getD 1 [] = if deg (L.getD 0 []) = 0 then [] else L.getD 0 [] ++ [1]) :
    WalkRule deg ([] :: L) := by
  intro i
  cases i with
  | zero =>
    simp only [Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
    exact stepOK_after_block hbound
  | succ k =>
    simpa only [Nat.add_succ, List.getD_cons_succ] using hL k

/-- The walk rule on a block of addresses followed by the separator and the rest of the walk. -/
private theorem stepOK_append_block (t : PlaneTree α) (i : ℕ) (L' : List (List ℕ))
    {deg : List ℕ → ℕ} {k : ℕ}
    (hdeg : ∀ v, deg (i :: v) = t.degreeAt v)
    (hT : WalkRule t.degreeAt t.contourAddresses)
    (hL'rule : WalkRule deg L')
    (hL'bound : ∀ j, L'.getD 0 [] = [j] →
      L'.getD 1 [] = if deg (L'.getD 0 []) = 0 then [] else L'.getD 0 [] ++ [1])
    (hroot : deg [] = i + k)
    (hL'0 : L'.getD 0 [] = if k = 0 then [] else [i + 1]) :
    WalkRule deg (t.contourAddresses.map (i :: ·) ++ [] :: L') := by
  set B := t.contourAddresses.map (i :: ·) with hBdef
  have hBlen : B.length = t.contourAddresses.length := by rw [hBdef, List.length_map]
  have hBL : ∀ {m : ℕ}, m < B.length →
      (B ++ [] :: L').getD m [] = i :: t.contourAddresses.getD m [] := fun hm ↦ by
    rw [hBdef]
    exact PlaneTree.getD_map_append (t := t) (i := i) (R := [] :: L') (hBlen ▸ hm)
  intro m; by_cases h1 : m + 2 < B.length
  · rw [hBL (by omega), hBL (by omega), hBL h1]
    exact stepOK_map_block t i hdeg hT (by rwa [hBlen] at h1)
  · by_cases h2 : m + 2 = B.length
    · have hLm : (B ++ [] :: L').getD m [] = i :: t.contourAddresses.getD m [] :=
        hBL (by omega)
      have hLm1 : (B ++ [] :: L').getD (m + 1) [] = [i] := by
        rw [hBL (by omega),
          t.contourAddresses_getD_of_le (by have := t.length_contourAddresses; omega)]
      have hLm2 : (B ++ [] :: L').getD (m + 2) [] = [] := by
        rw [h2, List.getD_append_right _ _ _ _ le_rfl]; simp
      rw [hLm, hLm1, hLm2]
      exact stepOK_map_last t i hdeg hT (by omega)
    · by_cases h3 : m + 1 = B.length
      · have hidx : m + 2 - B.length = 1 := by omega
        have hLm : (B ++ [] :: L').getD m [] = i :: [] := by
          rw [hBL (by omega),
            t.contourAddresses_getD_of_le (by have := t.length_contourAddresses; omega)]
        have hLm1 : (B ++ [] :: L').getD (m + 1) [] = [] := by
          rw [h3, List.getD_append_right _ _ _ _ le_rfl]; simp
        have hLm2 : (B ++ [] :: L').getD (m + 2) [] = L'.getD 0 [] := by
          rw [List.getD_append_right _ _ _ _ (by omega), hidx, List.getD_cons_succ]
        rw [hLm, hLm1, hLm2]
        exact stepOK_map_cross i k hroot hL'0
      · have hcons := walkRule_cons_nil hL'rule hL'bound
        exact stepOK_append_right (h := hcons) (P := B) (m := m) (by omega)

mutual
private theorem PlaneTree.walkRule_contourAddresses : ∀ t : PlaneTree α,
    WalkRule t.degreeAt t.contourAddresses
  | .node a ts => by
    rw [PlaneTree.contourAddresses_node]
    have hL : WalkRule (PlaneTree.node a ts).degreeAt
        (PlaneForest.childContourAddresses ts 1) := by
      simpa using PlaneForest.walkRule_childContourAddresses a [] ts
    have hb := PlaneForest.childContourAddresses_getD_one a [] ts
    exact walkRule_cons_nil hL (by simpa using hb)
private theorem PlaneForest.walkRule_childContourAddresses (a : α) :
    ∀ (ps ts : PlaneForest α),
      WalkRule (PlaneTree.node a (ps ++ ts)).degreeAt
        (PlaneForest.childContourAddresses ts (ps.length + 1))
  | ps, [] => by
    simp only [PlaneForest.childContourAddresses_nil]
    intro i
    unfold StepOK
    constructor <;> intro j h <;> simp at h
  | ps, t :: ts => by
    set i := ps.length + 1 with hi
    set T : PlaneTree α := PlaneTree.node a (ps ++ t :: ts) with hTdef
    set L' := PlaneForest.childContourAddresses ts (i + 1) with hL'def
    have hL_eq : PlaneForest.childContourAddresses (t :: ts) (ps.length + 1) =
        t.contourAddresses.map (i :: ·) ++ [] :: L' := by
      rw [PlaneForest.childContourAddresses_cons, ← hi]
    rw [hL_eq]
    have hTtree := PlaneTree.walkRule_contourAddresses t
    have hL'rule : WalkRule T.degreeAt L' := by
      have h := PlaneForest.walkRule_childContourAddresses a (ps ++ [t]) ts
      simpa [T, L', i, List.append_assoc] using h
    have hL'bound : ∀ j, L'.getD 0 [] = [j] →
        L'.getD 1 [] =
          if T.degreeAt (L'.getD 0 []) = 0 then [] else L'.getD 0 [] ++ [1] := by
      have h := PlaneForest.childContourAddresses_getD_one a (ps ++ [t]) ts
      simpa [T, L', i, List.append_assoc] using h
    have hdeg : ∀ v, T.degreeAt (i :: v) = t.degreeAt v := by
      intro v
      rw [hTdef, hi, PlaneTree.degreeAt_node_succ_cons]
      simp
    have hroot : T.degreeAt [] = i + ts.length := by
      rw [hTdef, PlaneTree.degreeAt_nil, hi]
      simp [PlaneTree.children_node]; omega
    have hL'0 : L'.getD 0 [] = if ts.length = 0 then [] else [i + 1] := by
      rcases Nat.eq_zero_or_pos ts.length with hk | hk
      · rw [ite_eq_left hk, hL'def, List.length_eq_zero_iff.1 hk]; simp
      · rw [ite_eq_right (Nat.ne_of_gt hk), hL'def]
        exact PlaneForest.childContourAddresses_getD_zero ts
          (List.length_pos_iff.1 hk) (i + 1)
    exact stepOK_append_block t i L' hdeg hTtree hL'rule hL'bound hroot hL'0
end

namespace PlaneTree

/-- The walk around a plane tree takes the next step after a step to a child from the vertex
reached `t.contourAddr (i + 1)`: back to `t.contourAddr i` when that vertex is a leaf
(`t.degreeAt (t.contourAddr (i + 1)) = 0`), and to its first child
`t.contourAddr (i + 1) ++ [1]` otherwise. Past the end of the walk `contourAddr` is `[]`, so the
hypothesis is impossible and no bound on `i` is needed. -/
theorem contourAddr_add_two_of_child (t : PlaneTree α) {i j : ℕ}
    (h : t.contourAddr (i + 1) = t.contourAddr i ++ [j]) :
    t.contourAddr (i + 2) =
      if t.degreeAt (t.contourAddr (i + 1)) = 0 then t.contourAddr i
        else t.contourAddr (i + 1) ++ [1] := by
  have h' : t.contourAddresses.getD (i + 1) [] = t.contourAddresses.getD i [] ++ [j] := by
    simpa [contourAddr_def] using h
  simpa [contourAddr_def] using (walkRule_contourAddresses t i).1 j h'

/-- The walk around a plane tree takes the next step after a step to a parent
`t.contourAddr (i + 1)` from its child `t.contourAddr i = t.contourAddr (i + 1) ++ [j]`: to the
parent's next child `t.contourAddr (i + 1) ++ [j + 1]` when
`j < t.degreeAt (t.contourAddr (i + 1))`, and to its own parent
`(t.contourAddr (i + 1)).dropLast` otherwise (so `[]` at the end of the walk). Past the end of the
walk `contourAddr` is `[]`, so the hypothesis is impossible and no bound on `i` is needed. -/
theorem contourAddr_add_two_of_parent (t : PlaneTree α) {i j : ℕ}
    (h : t.contourAddr i = t.contourAddr (i + 1) ++ [j]) :
    t.contourAddr (i + 2) =
      if j < t.degreeAt (t.contourAddr (i + 1)) then t.contourAddr (i + 1) ++ [j + 1]
        else (t.contourAddr (i + 1)).dropLast := by
  have h' : t.contourAddresses.getD i [] = t.contourAddresses.getD (i + 1) [] ++ [j] := by
    simpa [contourAddr_def] using h
  simpa [contourAddr_def] using (walkRule_contourAddresses t i).2 j h'

end PlaneTree

end TauCeti
