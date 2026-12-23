/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic

/-!
# Trees among combinatorial maps

A combinatorial map is a *tree* when it is planar with one face. A map with one face is connected,
since its face permutation is already transitive on the darts, so Euler's inequality says that it
has at most one vertex more than edges. It is a tree exactly when it has one vertex more than
edges.

This gives a criterion to recognize a tree: a map with `n` edges and one face is a tree if some
function on its darts is invariant under the rotation and takes at least `n + 1` values.

A tree has at least one edge here, since a map with no dart has no face.

## Main definitions

* `TauCeti.CombinatorialMap.IsTree`: planar with one face.

## Main statements

* `TauCeti.CombinatorialMap.isTree_iff_vertexCount_eq`: a map is a tree iff it has one face and
  one vertex more than edges.
* `TauCeti.CombinatorialMap.isTree_of_edgeCount_lt_ncard_range`: the criterion by a function on the
  darts that is invariant under the rotation.
-/

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D] {M : CombinatorialMap D}

variable (M) in
/-- A combinatorial map is a *tree* when it is planar with one face. -/
def IsTree : Prop := M.IsPlanar ∧ M.faceCount = 1

/-- A map is a tree iff it is planar with one face. -/
theorem isTree_iff : M.IsTree ↔ M.IsPlanar ∧ M.faceCount = 1 := Iff.rfl

/-- A map is a tree iff it has one face and one vertex more than edges. -/
theorem isTree_iff_vertexCount_eq :
    M.IsTree ↔ M.faceCount = 1 ∧ M.vertexCount = M.edgeCount + 1 := by
  rw [isTree_iff, and_comm]
  refine and_congr_right fun h ↦ ?_
  rw [isPlanar_iff, and_iff_right (isConnected_of_faceCount_eq_one h),
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, h]
  omega

/-- A tree is planar. -/
theorem IsTree.isPlanar (h : M.IsTree) : M.IsPlanar := h.1

/-- A tree has one face. -/
theorem IsTree.faceCount_eq_one (h : M.IsTree) : M.faceCount = 1 := h.2

/-- A tree has one vertex more than edges. -/
theorem IsTree.vertexCount_eq (h : M.IsTree) : M.vertexCount = M.edgeCount + 1 :=
  (isTree_iff_vertexCount_eq.1 h).2

/-- **Recognizing a tree.** If a function on the darts of a map with one face is invariant under the
rotation and has more values than the map has edges, then the map is a tree. -/
theorem isTree_of_edgeCount_lt_ncard_range {X : Type*} {f : D → X} (h : M.faceCount = 1)
    (hf : ∀ d, f (M.σ d) = f d) (hcard : M.edgeCount < (Set.range f).ncard) : M.IsTree :=
  isTree_iff_vertexCount_eq.2 ⟨h, le_antisymm
    (isConnected_of_faceCount_eq_one h).vertexCount_le_edgeCount_add_one
    (Nat.succ_le_of_lt (hcard.trans_le (by
      rw [vertexCount_def]
      exact M.σ.ncard_range_le_orbitCount hf)))⟩

end CombinatorialMap

end TauCeti
