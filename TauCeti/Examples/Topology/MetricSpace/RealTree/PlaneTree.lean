/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.CodedTree
public import TauCeti.Topology.MetricSpace.RealTree.PlaneTree
import TauCeti.Examples.Combinatorics.Tree.Plane.ScaledTree

/-!
# Examples: finite plane trees as compact real trees

A plane tree with at least two vertices and with edges of length `1` is a compact real tree, the
tree coded by its contour function: it is covered by one segment of length `1` for each vertex other
than the root. A point which is not a vertex is on exactly one of these edges.

In the planted cherry, whose root has one child `[1]` with two children, the edges above `[1, 1]`
and `[1, 2]` meet at `[1]`, not at the root. For a tree with one vertex, the coded tree is reduced
to its root.
-/

public section

open Set TauCeti.Examples.ScaledTree TauCeti.ScaledTree

namespace TauCeti.Examples.PlaneTreeEdges

variable {α : Type*}

/-- **A plane tree with edges of length `1` as a compact real tree**: the tree coded by the contour
function is covered by segments of length `1`, one for each vertex other than the root, when there
are at least two vertices. -/
example (t : PlaneTree α) (ht : 1 < t.size) :
    let T := CodedTree ((1 : ℝ) • t.contourFunction)
    let φ : TreeVertex t → T := fun u ↦ toCodedTree t zero_le_one (vertex t 1 u)
    IsRealTree T ∧ CompactSpace T ∧ (∀ u ≠ default, dist (φ (t.parent u)) (φ u) = 1) ∧
      ⋃ u ≠ default, treeSegment (φ (t.parent u)) (φ u) = univ := by
  intro T φ
  have hφ (u v) : dist (φ u) (φ v) = dist (vertex t 1 u) (vertex t 1 v) :=
    (isometry_toCodedTree t zero_le_one).dist_eq _ _
  refine ⟨isRealTree_codedTree _, inferInstance, fun u hu ↦ ?_, eq_univ_of_forall fun x ↦ ?_⟩
  · rw [hφ, dist_parent_vertex 1 hu, abs_one]
  rw [mem_iUnion₂]
  obtain ⟨u, hu⟩ := mem_iUnion.1 ((iUnion_treeSegment_toCodedTree_parent t zero_le_one).ge
    (mem_univ x))
  rcases eq_or_ne u default with rfl | hne
  · -- The root is an end of the edge above any of its children.
    obtain ⟨w, hne, hw⟩ := PlaneTree.exists_ne_default_and_parent_eq_default ht
    refine ⟨w, hne, ?_⟩
    rw [PlaneTree.parent_default, treeSegment_self, mem_singleton_iff] at hu
    rw [hw, hu]
    exact left_mem_treeSegment _ _
  · exact ⟨u, hne, hu⟩

/-- A point of the coded tree which is not the image of a vertex is on exactly one edge. -/
example (t : PlaneTree α) {a : ℝ} (ha : 0 ≤ a) {x : CodedTree (a • t.contourFunction)}
    (hx : x ∉ range (toCodedTree t ha)) :
    ∃! u, x ∈ treeSegment (toCodedTree t ha (vertex t a (t.parent u)))
      (toCodedTree t ha (vertex t a u)) := by
  obtain ⟨u, hu⟩ := mem_iUnion.1 ((iUnion_treeSegment_toCodedTree_parent t ha).ge (mem_univ x))
  refine ⟨u, hu, fun v hv ↦ by_contra fun hvu ↦ hx ?_⟩
  rcases ((isometry_toCodedTree t ha).treeSegment_parent_inter_treeSegment_parent hvu).le
    ⟨hv, hu⟩ |>.1 with rfl | rfl <;> exact mem_range_self _

/-- In the planted cherry, with edges of length `a > 0`, the edges above `[1, 1]` and `[1, 2]` meet
only at the vertex `[1]`, the parent of both, and not at the root. -/
example {a : ℝ} (ha : 0 < a) :
    let φ : TreeVertex plantedCherry → CodedTree (a • plantedCherry.contourFunction) :=
      fun u ↦ toCodedTree plantedCherry ha.le (vertex plantedCherry a u)
    let u : TreeVertex plantedCherry := ⟨[1], by simp [vertices_plantedCherry]⟩
    let v : TreeVertex plantedCherry := ⟨[1, 1], by simp [vertices_plantedCherry]⟩
    let w : TreeVertex plantedCherry := ⟨[1, 2], by simp [vertices_plantedCherry]⟩
    treeSegment (φ u) (φ v) ∩ treeSegment (φ u) (φ w) = {φ u} ∧ φ u ≠ CodedTree.root _ := by
  intro φ u v w
  have hφ : Function.Injective φ :=
    (isometry_toCodedTree _ ha.le).injective.comp (injective_vertex _ ha.ne')
  have hv : plantedCherry.parent v = u := Subtype.ext (by simp [u, v])
  have hw : plantedCherry.parent w = u := Subtype.ext (by simp [u, w])
  have hvw : v ≠ w := by simp [v, w]
  constructor
  · have h := (isometry_toCodedTree _ ha.le).treeSegment_parent_inter_treeSegment_parent hvw
    rw [hv, hw] at h
    refine h.trans ?_
    ext x
    have := hφ.ne hvw
    grind
  · rw [← toCodedTree_root _ ha.le, root_def]
    exact hφ.ne (by simp [u])

/-- For a tree with one vertex, the coded tree is reduced to its root. -/
example (b : α) {a : ℝ} (ha : 0 ≤ a) :
    (univ : Set (CodedTree (a • (PlaneTree.leaf b).contourFunction))) = {CodedTree.root _} := by
  have h (u) : vertex (PlaneTree.leaf b) a u = root _ a := Subsingleton.elim _ _
  simp only [← iUnion_treeSegment_toCodedTree_parent (PlaneTree.leaf b) ha, h, toCodedTree_root,
    treeSegment_self, iUnion_const]

end TauCeti.Examples.PlaneTreeEdges
