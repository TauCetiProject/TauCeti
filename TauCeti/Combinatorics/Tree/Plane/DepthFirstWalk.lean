/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Contour
public import TauCeti.Combinatorics.Tree.Plane.HeightFunction
public import TauCeti.Data.List.CommonPrefix
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Defs
import TauCeti.Combinatorics.Tree.Plane.ForestContour
import TauCeti.Data.List.FindIdx
import TauCeti.Data.List.GetD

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

## Main results

* `TauCeti.PlaneTree.idxOf_contourAddresses_add_length`: if a vertex `u` has index `i` in
  depth-first order, the walk first visits it at the step `2 * i - u.length`.
  `TauCeti.PlaneTree.idxOf_contourAddresses_getD_vertices` and
  `TauCeti.PlaneTree.contour_getD_two_mul_sub` state this with the height function `H`: the first
  visit of the `i`-th vertex is at the step `2 * i - H_i`, where the contour equals `H_i`.
* `TauCeti.PlaneTree.isLeast_contour_Icc`: between two steps at which the walk visits `u` and `v`,
  the least value of the contour is the length of the longest common prefix of `u` and `v`, which
  is the depth of their most recent common ancestor.
  `TauCeti.PlaneTree.isLeast_contour_Icc_idxOf` states it for the first visits of `u ≤ v`, and
  `TauCeti.PlaneTree.isLeast_contour_commonAncestor` states it for the `i`-th and the `j`-th
  vertices.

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
      have hl' : l < t.contourAddresses.length := by simpa [hA] using hl
      rw [List.getD_append _ _ _ _ hl, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl']
      simp [hA]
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

end TauCeti
