/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.ContourMap

/-!
# Examples of contour maps of plane trees

The plane tree with one edge has the single edge as contour map, while the loop, the other map with
one edge, has two faces and is not a tree. With two edges there are two plane trees, the path from
the root and the root with two children, and two trees whose darts are numbered along the face. The
third way to pair four darts numbered along one face gives a map with one vertex, which is not a
tree: one face is not enough. The root with three leaf children is an example with three edges.
-/

public section

namespace TauCeti.Examples.ContourMap

open Equiv PlaneTree CombinatorialMap

/-- The single edge is the contour map of the plane tree with one edge. -/
theorem isContourMap_singleEdge : (node () [leaf ()]).IsContourMap
    (ofFacePerm (finRotate (2 * 1))
      (swap 0 1) (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)) where
  size_eq := by simp
  facePerm_eq := by rw [facePerm_ofFacePerm]
  contourAddr_α i := by
    rw [ofFacePerm_α]
    fin_cases i <;> simp [contourAddr_def]

/-- The single edge is a tree. -/
example : (ofFacePerm (finRotate (2 * 1))
    (swap 0 1) (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)).IsTree :=
  isContourMap_singleEdge.isTree one_ne_zero

/-- The loop has two faces, so it is not a tree. -/
example : ¬ (ofFacePerm (1 : Perm (Fin 2))
    (swap 0 1) (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)).IsTree := by
  intro h
  simpa [faceCount_def, orbitCount_one] using h.faceCount_eq_one

/-- The path with two edges, rooted at one end. -/
def path : CombinatorialMap (Fin (2 * 2)) :=
  ofFacePerm (finRotate (2 * 2))
    (swap 0 3 * swap 1 2) (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The path with two edges, rooted at its middle vertex. -/
def cherry : CombinatorialMap (Fin (2 * 2)) :=
  ofFacePerm (finRotate (2 * 2))
    (swap 0 1 * swap 2 3) (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The edges of the path rooted at its middle vertex are `{0, 1}` and `{2, 3}`. -/
@[simp]
theorem cherry_α : cherry.α = swap 0 1 * swap 2 3 := by rw [cherry, ofFacePerm_α]

/-- The darts `0` and `2` of the path rooted at its middle vertex start at this vertex, and the
darts `1` and `3` start at the two ends. -/
@[simp]
theorem cherry_σ : cherry.σ = swap 0 2 := by
  rw [cherry, ofFacePerm_σ]
  decide

/-- The rotation of the path rooted at one end turns around the middle vertex. -/
@[simp]
theorem path_σ : path.σ = swap 1 3 := by
  rw [path, ofFacePerm_σ]
  decide

/-- The path rooted at one end is the contour map of the plane tree in which the root has one child,
which has one child. -/
theorem isContourMap_path : (node () [node () [leaf ()]]).IsContourMap path where
  size_eq := by simp
  facePerm_eq := by rw [path, facePerm_ofFacePerm]
  contourAddr_α i := by
    rw [path, ofFacePerm_α]
    fin_cases i <;> simp [contourAddr_def, swap_apply_def]

/-- The path rooted at its middle vertex is the contour map of the plane tree in which the root has
two children. -/
theorem isContourMap_cherry : (node () [leaf (), leaf ()]).IsContourMap cherry where
  size_eq := by simp
  facePerm_eq := by rw [cherry, facePerm_ofFacePerm]
  contourAddr_α i := by
    rw [cherry, ofFacePerm_α]
    fin_cases i <;> simp [contourAddr_def, swap_apply_def]

/-- The root with three leaf children in contour order: the even darts leave the root, and the odd
darts leave the leaves. -/
def threeLeaves : CombinatorialMap (Fin (2 * 3)) :=
  ofFacePerm (finRotate (2 * 3)) (swap 0 1 * swap 2 3 * swap 4 5)
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The edges of the root with three leaf children are `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
@[simp]
theorem threeLeaves_α : threeLeaves.α = swap 0 1 * swap 2 3 * swap 4 5 := by
  rw [threeLeaves, ofFacePerm_α]

/-- The darts `0`, `2` and `4` of the root with three leaf children start at the root, in this
order, and the darts `1`, `3` and `5` start at the leaves. -/
@[simp]
theorem threeLeaves_σ : threeLeaves.σ = swap 0 2 * swap 2 4 := by
  rw [threeLeaves, ofFacePerm_σ]
  decide

/-- The root with three leaf children is the contour map of the plane tree in which the root has
three children. -/
theorem isContourMap_threeLeaves :
    (node () [leaf (), leaf (), leaf ()]).IsContourMap threeLeaves where
  size_eq := by simp
  facePerm_eq := by rw [threeLeaves, facePerm_ofFacePerm]
  contourAddr_α i := by
    rw [threeLeaves, ofFacePerm_α]
    fin_cases i <;> simp [contourAddr_def, swap_apply_def]

/-- The root of the cherry has degree two, and the root of the path has degree one. -/
example : cherry.vertexDegree 0 = 2 ∧ path.vertexDegree 0 = 1 := by
  simp [isContourMap_cherry.vertexDegree_eq, isContourMap_path.vertexDegree_eq]

/-- There are two trees with two edges and darts numbered along the face. -/
example : Nat.card {T : CombinatorialMap (Fin (2 * 2)) //
    T.IsTree ∧ T.facePerm = finRotate (2 * 2)} = 2 := by
  rw [natCard_isTree_and_facePerm_eq_finRotate two_ne_zero, catalan_two]

/-- Pairing the opposite steps of a face with four darts gives a map with one face and one vertex.
It is not a tree. -/
example : ¬ (ofFacePerm (finRotate (2 * 2))
    (swap 0 2 * swap 1 3) (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)).IsTree := by
  intro h
  have hV := h.vertexCount_eq
  rw [vertexCount_def, ofFacePerm_σ, orbitCount_eq_one_of_forall_sameCycle (by decide),
    edgeCount_fin] at hV
  omega

/-- The endpoints of the rotated darts `σ 0`, `σ 1`, `σ 2`, `σ 3` in the cherry and in the path
rooted at one end. -/
example :
    (let a := (node () [leaf (), leaf ()]).contourAddr
     a (cherry.σ 0 + 1) = [2] ∧ a (cherry.σ 1 + 1) = [] ∧
       a (cherry.σ 2 + 1) = [1] ∧ a (cherry.σ 3 + 1) = []) ∧
    (let a := (node () [node () [leaf ()]]).contourAddr
     a (path.σ 0 + 1) = [1] ∧ a (path.σ 1 + 1) = [] ∧
       a (path.σ 2 + 1) = [1] ∧ a (path.σ 3 + 1) = [1, 1]) := by
  simp [contourAddr_def, swap_apply_def]

end TauCeti.Examples.ContourMap
