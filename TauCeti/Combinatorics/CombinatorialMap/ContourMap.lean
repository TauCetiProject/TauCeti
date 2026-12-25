/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.IsTree
public import TauCeti.Combinatorics.Tree.Plane.DepthFirstWalk
public import TauCeti.Combinatorics.TreeWalk.Pairing
public import TauCeti.Combinatorics.TreeWalk.PlaneTree
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Tree.Plane.Enumeration

/-!
# Plane trees as combinatorial maps

The depth-first walk around a plane tree `t` with `n` edges makes `2 * n` steps, and crosses each
edge once in each direction. Take these steps as darts: the dart `i : Fin (2 * n)` goes from the
address `t.contourAddr i` to the address `t.contourAddr (i + 1)`. The edge involution sends a step
to the step that crosses the same edge in the opposite direction, and the face permutation sends a
step to the next one, cyclically. This is the *contour map* of `t`: it is `t` drawn in the plane,
and for `n ≠ 0` the walk follows the boundary of its single face, starting with the dart `0`, the
step from the root to its first child.

An unlabelled plane tree is determined by its contour map. For `n ≠ 0` the contour map is a tree,
and its vertices are those of `t`: two darts start at the same vertex of the map iff they start at
the same address. Still for `n ≠ 0`, the contour maps are exactly the trees on `Fin (2 * n)` whose
face permutation is `finRotate (2 * n)`. The plane tree with one vertex has the map with no dart as
contour map, which is not a tree since it has no face.

The edge involution is the planar matching of the closed tree walk of `t`
(`TauCeti.PlaneTree.IsContourMap.α_eq_toPlanarMatching`).

## Main definitions

* `TauCeti.PlaneTree.IsContourMap`: the predicate that a map is the contour map of a plane tree.
* `TauCeti.PlaneTree.contourMap`: the contour map of a plane tree.
* `TauCeti.PlaneTree.contourMapEquiv`: unlabelled plane trees with `n ≠ 0` edges are the trees on
  `Fin (2 * n)` with face permutation `finRotate (2 * n)`.

## Main statements

* `TauCeti.PlaneTree.existsUnique_isContourMap`: a plane tree has exactly one contour map.
* `TauCeti.PlaneTree.IsContourMap.isTree`: for `n ≠ 0`, this map is a tree.
* `TauCeti.PlaneTree.IsContourMap.vertexOf_eq_vertexOf_iff`,
  `TauCeti.PlaneTree.IsContourMap.vertexDegree_eq`: for `n ≠ 0`, its vertices are the vertices of
  the plane tree, with their numbers of neighbours as degrees.
* `TauCeti.PlaneTree.IsContourMap.left_unique`: a contour map determines the unlabelled plane tree.
* `TauCeti.CombinatorialMap.IsTree.exists_isContourMap`: a tree with face permutation
  `finRotate (2 * n)` is a contour map.
* `TauCeti.CombinatorialMap.natCard_isTree_and_facePerm_eq_finRotate`: for `n ≠ 0`, there are
  `catalan n` such trees.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, §5.4.2, p. 31, for plane trees embedded in
  the plane and the contour exploration of their corners.
-/

open Equiv Finset

public section

namespace TauCeti

variable {α : Type*} {n : ℕ}

namespace PlaneTree

open TreeWalk

/-- A map `T` on `Fin (2 * n)` is the *contour map* of a plane tree `t` with `n` edges when the dart
`i` is the step from `t.contourAddr i` to `t.contourAddr (i + 1)` of the depth-first walk around
`t`: the face permutation goes to the next step, cyclically, and the edge involution goes to the
step that crosses the same edge in the opposite direction. It is enough to ask that the opposite
step starts where the step ends, by `TauCeti.PlaneTree.IsContourMap.contourAddr_α_add_one`. -/
structure IsContourMap (t : PlaneTree α) (T : CombinatorialMap (Fin (2 * n))) : Prop where
  /-- The tree has `n` edges. -/
  size_eq : t.size = n + 1
  /-- The face permutation goes to the next step of the walk, and from the last one to the first. -/
  facePerm_eq : T.facePerm = finRotate (2 * n)
  /-- The opposite dart of a step starts where the step ends. -/
  contourAddr_α : ∀ i, t.contourAddr (T.α i) = t.contourAddr (i + 1)

namespace IsContourMap

variable {t : PlaneTree α} {T : CombinatorialMap (Fin (2 * n))}

/-- The opposite dart of a step ends where the step starts. -/
theorem contourAddr_α_add_one (h : t.IsContourMap T) (i : Fin (2 * n)) :
    t.contourAddr (T.α i + 1) = t.contourAddr i := by
  rw [← h.contourAddr_α, T.α_α]

/-- The rotation does not change the address at which a dart starts. -/
theorem contourAddr_σ (h : t.IsContourMap T) (i : Fin (2 * n)) :
    t.contourAddr (T.σ i) = t.contourAddr i := by
  have hσ : T.σ i = finRotate (2 * n) (T.α i) := by
    rw [← h.facePerm_eq, ← Perm.mul_apply, T.facePerm_mul_α]
  rw [hσ, contourAddr_finRotate h.size_eq, h.contourAddr_α_add_one]

/-- The edge involution of the contour map of a tree is the planar matching of its closed tree
walk. -/
theorem α_eq_toPlanarMatching (h : t.IsContourMap T) :
    T.α = (t.toClosedTreeWalk h.size_eq).toPlanarMatching.val.val := by
  ext i : 1
  refine ((ClosedTreeWalk.toPlanarMatching_apply_eq_iff _ i _).2 ⟨T.α_free i, ?_⟩).symm
  have h₁ := (toClosedTreeWalk_eq_iff h.size_eq (i := T.α i) (j := i + 1)).2
    (h.contourAddr_α i)
  have h₂ := (toClosedTreeWalk_eq_iff h.size_eq (i := T.α i + 1) (j := i)).2
    (h.contourAddr_α_add_one i)
  rw [h₁, h₂, Sym2.eq_swap]

/-- The opposite dart of a step is the only step that crosses the same edge in the opposite
direction. -/
theorem α_apply_eq_iff (h : t.IsContourMap T) {i j : Fin (2 * n)} :
    T.α i = j ↔ t.contourAddr j = t.contourAddr (i + 1) ∧
      t.contourAddr (j + 1) = t.contourAddr i := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨h.contourAddr_α i, h.contourAddr_α_add_one i⟩
  · have hne : j ≠ i := by
      rintro rfl
      exact t.contourAddr_ne_contourAddr_add_one (by have := h.size_eq; omega) h₁
    rw [h.α_eq_toPlanarMatching, ClosedTreeWalk.toPlanarMatching_apply_eq_iff,
      (toClosedTreeWalk_eq_iff h.size_eq).2 h₁, (toClosedTreeWalk_eq_iff h.size_eq).2 h₂]
    exact ⟨hne, Sym2.eq_swap⟩

/-- A plane tree has at most one contour map. -/
theorem right_unique {T' : CombinatorialMap (Fin (2 * n))} (h : t.IsContourMap T)
    (h' : t.IsContourMap T') : T = T' :=
  CombinatorialMap.ext_facePerm (h.facePerm_eq.trans h'.facePerm_eq.symm)
    (h.α_eq_toPlanarMatching.trans h'.α_eq_toPlanarMatching.symm)

/-- An unlabelled plane tree is determined by its contour map. -/
theorem left_unique [Subsingleton α] {t' : PlaneTree α} (h : t.IsContourMap T)
    (h' : t'.IsContourMap T) : t = t' :=
  (toClosedTreeWalk_inj h.size_eq h'.size_eq).1 <| ClosedTreeWalk.toPlanarMatching_inj.1 <|
    Subtype.ext <| Subtype.ext <| h.α_eq_toPlanarMatching.symm.trans h'.α_eq_toPlanarMatching

/-- The contour map of a plane tree with at least one edge has one face. -/
theorem faceCount_eq_one (h : t.IsContourMap T) (hn : n ≠ 0) : T.faceCount = 1 := by
  rw [CombinatorialMap.faceCount_def, h.facePerm_eq, orbitCount_finRotate, ite_eq_right (by omega)]

/-- The darts of the contour map start at one address more than the map has edges. -/
private theorem ncard_range (h : t.IsContourMap T) (hn : n ≠ 0) :
    (Set.range fun i : Fin (2 * n) ↦ t.contourAddr i).ncard = T.edgeCount + 1 := by
  rw [range_contourAddr h.size_eq hn, ← List.coe_toFinset, Set.ncard_coe_finset,
    card_toFinset_vertices, h.size_eq, T.edgeCount_fin]

/-- **The contour map of a plane tree with at least one edge is a tree.** -/
theorem isTree (h : t.IsContourMap T) (hn : n ≠ 0) : T.IsTree :=
  CombinatorialMap.isTree_of_edgeCount_lt_ncard_range
    (CombinatorialMap.isConnected_of_faceCount_eq_one (h.faceCount_eq_one hn)) h.contourAddr_σ
    (by rw [h.ncard_range hn]; omega)

/-- **The vertices of the contour map are the vertices of the plane tree**: two darts start at the
same vertex of the map iff they start at the same address. For `n ≠ 0`, every vertex of the plane
tree is the address of a dart by `TauCeti.PlaneTree.range_contourAddr`. For `n = 0` the map has no
dart, so it has no vertex, while the plane tree has one. -/
theorem vertexOf_eq_vertexOf_iff (h : t.IsContourMap T) {i j : Fin (2 * n)} :
    T.vertexOf i = T.vertexOf j ↔ t.contourAddr i = t.contourAddr j := by
  have hn : n ≠ 0 := by have := i.isLt; omega
  rw [T.vertexOf_eq_vertexOf_iff]
  exact T.σ.sameCycle_iff_apply_eq h.contourAddr_σ
    (by rw [h.ncard_range hn, ← T.vertexCount_def, (h.isTree hn).vertexCount_eq])

/-- The contour map of a plane tree with at least one edge has as many vertices as the tree. -/
theorem vertexCount_eq (h : t.IsContourMap T) (hn : n ≠ 0) : T.vertexCount = t.size := by
  rw [(h.isTree hn).vertexCount_eq, h.size_eq, T.edgeCount_fin]

/-- The degree of a vertex of the contour map is its number of neighbours in the plane tree: its
children, and its parent when it is not the root. -/
theorem vertexDegree_eq (h : t.IsContourMap T) (i : Fin (2 * n)) :
    T.vertexDegree i =
      t.degreeAt (t.contourAddr i) + if t.contourAddr i = [] then 0 else 1 := by
  rw [← card_filter_contourAddr_eq h.size_eq (contourAddr_mem_vertices t i),
    CombinatorialMap.vertexDegree_def, ← Perm.ncard_setOf_sameCycle, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp [← CombinatorialMap.vertexOf_eq_vertexOf_iff, h.vertexOf_eq_vertexOf_iff, eq_comm]

end IsContourMap

/-- The *contour map* of a plane tree with `n` edges. The dart `i` is the step from
`t.contourAddr i` to `t.contourAddr (i + 1)` of the depth-first walk around the tree. The map is
characterized by `TauCeti.PlaneTree.isContourMap_iff_eq_contourMap`. -/
def contourMap (t : PlaneTree α) (ht : t.size = n + 1) : CombinatorialMap (Fin (2 * n)) :=
  .ofFacePerm (finRotate (2 * n)) (t.toClosedTreeWalk ht).toPlanarMatching.val.val
    (t.toClosedTreeWalk ht).toPlanarMatching.val.property

/-- The contour map of a plane tree is a contour map of this tree. -/
theorem isContourMap_contourMap (t : PlaneTree α) (ht : t.size = n + 1) :
    t.IsContourMap (t.contourMap ht) where
  size_eq := ht
  facePerm_eq := by rw [contourMap, CombinatorialMap.facePerm_ofFacePerm]
  contourAddr_α i := by
    rw [← toClosedTreeWalk_eq_iff ht, contourMap, CombinatorialMap.ofFacePerm_α,
      ClosedTreeWalk.val_toPlanarMatching_apply]

/-- The face permutation of the contour map goes to the next step of the walk, cyclically. -/
@[simp]
theorem facePerm_contourMap (t : PlaneTree α) (ht : t.size = n + 1) :
    (t.contourMap ht).facePerm = finRotate (2 * n) :=
  (t.isContourMap_contourMap ht).facePerm_eq

/-- The opposite dart of a step in the contour map starts where the step ends. -/
@[simp]
theorem contourAddr_contourMap_α (t : PlaneTree α) (ht : t.size = n + 1) (i : Fin (2 * n)) :
    t.contourAddr ((t.contourMap ht).α i) = t.contourAddr (i + 1) :=
  (t.isContourMap_contourMap ht).contourAddr_α i

/-- The opposite dart of a step in the contour map ends where the step starts. -/
@[simp]
theorem contourAddr_contourMap_α_add_one (t : PlaneTree α) (ht : t.size = n + 1)
    (i : Fin (2 * n)) : t.contourAddr ((t.contourMap ht).α i + 1) = t.contourAddr i :=
  (t.isContourMap_contourMap ht).contourAddr_α_add_one i

/-- The rotation of the contour map does not change the address at which a dart starts. -/
@[simp]
theorem contourAddr_contourMap_σ (t : PlaneTree α) (ht : t.size = n + 1) (i : Fin (2 * n)) :
    t.contourAddr ((t.contourMap ht).σ i) = t.contourAddr i :=
  (t.isContourMap_contourMap ht).contourAddr_σ i

/-- A map is a contour map of a plane tree iff it is the contour map of this tree. -/
theorem isContourMap_iff_eq_contourMap {t : PlaneTree α} (ht : t.size = n + 1)
    {T : CombinatorialMap (Fin (2 * n))} : t.IsContourMap T ↔ T = t.contourMap ht :=
  ⟨fun h ↦ h.right_unique (t.isContourMap_contourMap ht), fun h ↦ h ▸ t.isContourMap_contourMap ht⟩

/-- Every plane tree with `n` edges has exactly one contour map. -/
theorem existsUnique_isContourMap {t : PlaneTree α} (ht : t.size = n + 1) :
    ∃! T : CombinatorialMap (Fin (2 * n)), t.IsContourMap T :=
  ⟨_, t.isContourMap_contourMap ht, fun _ h ↦ (isContourMap_iff_eq_contourMap ht).1 h⟩

/-- **A tree whose darts are numbered along its face is a contour map**: if a tree on `Fin (2 * n)`
has face permutation `finRotate (2 * n)`, then it is the contour map of a plane tree. -/
theorem _root_.TauCeti.CombinatorialMap.IsTree.exists_isContourMap
    {T : CombinatorialMap (Fin (2 * n))} (hT : T.IsTree) (hφ : T.facePerm = finRotate (2 * n)) :
    ∃ t : PlaneTree Unit, t.IsContourMap T := by
  obtain ⟨i₀⟩ := hT.isPlanar.isConnected.nonempty
  have : NeZero n := ⟨by have := i₀.isLt; omega⟩
  -- A tree has as many vertices as possible, so its edges do not cross.
  have hα : T.α.IsNoncrossingMatching := by
    rw [← T.isPerfectMatching_α.orbitCount_finRotate_mul_eq_iff]
    rw [← hφ, T.facePerm_mul_α, ← T.vertexCount_def, hT.vertexCount_eq, T.edgeCount_fin]
  obtain ⟨⟨t, ht⟩, hw⟩ := ((equivClosedTreeWalk n).trans
    (ClosedTreeWalk.planarMatchingEquiv n)).surjective ⟨⟨T.α, T.isPerfectMatching_α⟩, hα⟩
  rw [Equiv.trans_apply, equivClosedTreeWalk_apply, ClosedTreeWalk.planarMatchingEquiv_apply] at hw
  refine ⟨t, (isContourMap_iff_eq_contourMap ht).2 (CombinatorialMap.ext_facePerm ?_ ?_)⟩
  · rw [hφ, facePerm_contourMap]
  · rw [(t.isContourMap_contourMap ht).α_eq_toPlanarMatching, hw]

/-- **Plane trees as maps.** For `n ≠ 0`, sending a plane tree to its contour map is a bijection
from the unlabelled plane trees with `n` edges to the trees on `Fin (2 * n)` whose face permutation
is `finRotate (2 * n)`. -/
noncomputable def contourMapEquiv (hn : n ≠ 0) : {t : PlaneTree Unit // t.size = n + 1} ≃
    {T : CombinatorialMap (Fin (2 * n)) // T.IsTree ∧ T.facePerm = finRotate (2 * n)} :=
  .ofBijective (fun t ↦ ⟨t.val.contourMap t.property,
      (t.val.isContourMap_contourMap t.property).isTree hn,
      (t.val.isContourMap_contourMap t.property).facePerm_eq⟩)
    ⟨fun t t' h ↦ Subtype.ext <| (t.val.isContourMap_contourMap t.property).left_unique <|
      (isContourMap_iff_eq_contourMap t'.property).2 (congrArg Subtype.val h),
    fun T ↦ by
      obtain ⟨t, ht⟩ := T.property.1.exists_isContourMap T.property.2
      exact ⟨⟨t, ht.size_eq⟩,
        Subtype.ext ((isContourMap_iff_eq_contourMap ht.size_eq).1 ht).symm⟩⟩

/-- The equivalence sends a plane tree to its contour map. -/
@[simp]
theorem contourMapEquiv_apply_coe (hn : n ≠ 0) (t : {t : PlaneTree Unit // t.size = n + 1}) :
    (contourMapEquiv hn t : CombinatorialMap (Fin (2 * n))) = t.val.contourMap t.property := (rfl)

/-- For `n ≠ 0`, exactly `catalan n` maps on `Fin (2 * n)` are trees with face permutation
`finRotate (2 * n)`. -/
theorem _root_.TauCeti.CombinatorialMap.natCard_isTree_and_facePerm_eq_finRotate (hn : n ≠ 0) :
    Nat.card {T : CombinatorialMap (Fin (2 * n)) // T.IsTree ∧ T.facePerm = finRotate (2 * n)} =
      catalan n := by
  rw [← Nat.card_congr (contourMapEquiv hn), card_planeTree_size (by omega), Nat.add_sub_cancel]

end PlaneTree

end TauCeti
