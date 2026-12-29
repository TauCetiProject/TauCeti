/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Successor
public import TauCeti.Examples.Combinatorics.CombinatorialMap.ContourMap
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps

/-!
# Examples of successors of labelled corners

* The tree with one edge, root label `0` and child label `1`, with both corners active: the
  successor of the corner of the child is the corner of the root, which has no successor.
* The cherry, a root of label `0` with two children of label `1`, with all corners active: the
  successor of each leaf is the next corner of the root.
* A star with four leaves, only the leaves being active, with labels `1, 3, 0, 2` in contour order.
  The unit-drop condition fails, and the arcs from the first leaf to the third one and from the
  second leaf to the fourth one cross.
-/

public section

open Equiv Function Set

namespace TauCeti.Examples.SuccessorClosure

open CombinatorialMap ContourMap SmallMaps

/-! ### One edge -/

/-- The labels `0` at the root and `1` at the child. -/
def edgeLabel : Fin 2 → ℤ := ![0, 1]

/-- The labels of the single edge, dart by dart. -/
theorem edgeLabel_def : edgeLabel = ![0, 1] := (rfl)

-- The labels satisfy the unit-drop condition.
example : singleEdge.IsUnitDrop edgeLabel univ := isUnitDrop_univ_iff.2 (by decide)

/-- The successor of the corner of the child is the corner of the root, which has no successor. -/
theorem closureSucc_singleEdge : singleEdge.closureSucc edgeLabel univ 1 = some 0 ∧
    singleEdge.closureSucc edgeLabel univ 0 = none := by
  have hφ : singleEdge.facePerm 1 = 0 := by
    rw [facePerm_def]
    decide
  constructor
  · rw [closureSucc_eq_some_facePerm (mem_univ _) (by rw [hφ]; decide), hφ]
  · refine (closureSucc_eq_none_iff_forall_faceOf
      (singleEdge.facePerm.injective.mem_periodicPts 0)).2 fun d' _ _ ↦ ?_
    fin_cases d' <;> decide

/-! ### The cherry -/

/-- The labels `0` at the root and `1` at the two children. -/
def cherryLabel : Fin (2 * 2) → ℤ := ![0, 1, 0, 1]

/-- The labels of the cherry, dart by dart. -/
theorem cherryLabel_def : cherryLabel = ![0, 1, 0, 1] := (rfl)

/-- The labels of the cherry are constant around its vertices. -/
theorem cherryLabel_σ (d : Fin (2 * 2)) : cherryLabel (cherry.σ d) = cherryLabel d := by
  rw [cherry_σ, cherryLabel_def]
  revert d
  decide

/-- The labels of the cherry change by at most `1` along its edges. -/
theorem abs_cherryLabel_α_sub_le_one (d : Fin (2 * 2)) :
    |cherryLabel (cherry.α d) - cherryLabel d| ≤ 1 := by
  rw [cherry_α, cherryLabel_def]
  revert d
  decide

/-- The successor of each leaf of the cherry is the next corner of the root, and the corners of the
root have no successor. -/
theorem closureSucc_cherry (d : Fin (2 * 2)) :
    cherry.closureSucc cherryLabel univ d = ![none, some 2, none, some 0] d := by
  have hroot (d : Fin (2 * 2)) (hd : cherryLabel d = 0) :
      cherry.closureSucc cherryLabel univ d = none :=
    (closureSucc_eq_none_iff_forall_faceOf
      (cherry.facePerm.injective.mem_periodicPts d)).2 fun d' _ _ ↦ by
      rw [hd]
      fin_cases d' <;> decide
  have hleaf (d : Fin (2 * 2)) (hd : cherryLabel (finRotate (2 * 2) d) = cherryLabel d - 1) :
      cherry.closureSucc cherryLabel univ d = some (finRotate (2 * 2) d) := by
    rw [← isContourMap_cherry.facePerm_eq] at hd ⊢
    exact closureSucc_eq_some_facePerm (mem_univ _) hd
  fin_cases d
  · exact hroot 0 (by decide)
  · exact hleaf 1 (by decide)
  · exact hroot 2 (by decide)
  · exact hleaf 3 (by decide)

/-! ### Crossing arcs without the unit-drop condition -/

/-- The star with four leaves in contour order: the even darts leave the root, the odd darts leave
the leaves. -/
def star : CombinatorialMap (Fin 8) :=
  ofFacePerm (finRotate 8) (swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7)
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The star in terms of its face permutation and its edge involution. -/
theorem star_def : star =
    ofFacePerm (finRotate 8) (swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7)
      (isPerfectMatching_iff.2 ⟨by decide, by decide⟩) := (rfl)

/-- The contour of the star visits the darts in the order of their numbers. -/
theorem facePerm_star : star.facePerm = finRotate 8 := by
  rw [star_def, facePerm_ofFacePerm]

/-- The labels `1, 3, 0, 2` of the four leaves in contour order. The root is not active and has
label `4`. -/
def starLabel : Fin 8 → ℤ := ![4, 1, 4, 3, 4, 0, 4, 2]

/-- The labels of the star, dart by dart. -/
theorem starLabel_def : starLabel = ![4, 1, 4, 3, 4, 0, 4, 2] := (rfl)

/-- The corners of the leaves. -/
def starLeaves : Set (Fin 8) := {1, 3, 5, 7}

/-- The corners of the leaves are the odd darts `1, 3, 5, 7`. -/
@[simp]
theorem mem_starLeaves {d : Fin 8} : d ∈ starLeaves ↔ d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
  simp [starLeaves]

/-- The corners `1, 3, 5, 7` come in this order on the contour, and the arcs `1 → 5` and `3 → 7`
cross. -/
theorem closureSucc_star : star.closureSucc starLabel starLeaves 1 = some 5 ∧
    star.closureSucc starLabel starLeaves 3 = some 7 := by
  constructor <;>
  · refine closureSucc_eq_some_iff.2 ⟨4, by simp, by rw [facePerm_star]; decide,
      ⟨by simp, by decide⟩, fun i hi hi4 ⟨_, h⟩ ↦ ?_⟩
    rw [facePerm_star] at h
    interval_cases i <;> exact absurd h (by decide)

-- The unit-drop condition fails between the second and the third leaf.
example : ¬ star.IsUnitDrop starLabel starLeaves := fun h ↦ by
  have hnext : nextVisit star.facePerm starLeaves 3 = some 5 := by
    refine nextVisit_eq_some_iff.2 ⟨2, two_pos, by rw [facePerm_star]; decide,
      by simp, fun i hi hi2 hx ↦ ?_⟩
    obtain rfl : i = 1 := by omega
    simp [facePerm_star] at hx
  exact absurd (isUnitDrop_iff.1 h 3 (by simp) 5 hnext) (by decide)

end TauCeti.Examples.SuccessorClosure
