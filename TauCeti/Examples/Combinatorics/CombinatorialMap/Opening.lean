/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Opening
public import TauCeti.Examples.Combinatorics.CombinatorialMap.Bipartite

/-!
# Examples of openings of labelled quadrangulations

The path of two edges, the map `cherry` of the examples of contour maps, has three vertices and one
face of degree `4`. Label its middle vertex (the darts `0` and `2`) by `1`, and its two leaves (the
darts `1` and `3`) by `0` and `2`. This labelled quadrangulation opens to a single edge whose two
darts are the darts `1` and `2` of the path, with labels `1` and `2`.
-/

public section

namespace TauCeti.Examples.OpeningMap

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.ContourMap TauCeti.Examples.BipartiteMap

/-- The labels `0`, `1`, `2` on the path of two edges: the middle vertex has label `1`, the leaf
of the dart `1` has label `0`, and the leaf of the dart `3` has label `2`. -/
def pathLabel : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 2

/-- The label `pathLabel` is constant under the rotation of the path. -/
theorem pathLabel_cherry_σ :
    ∀ x : Fin 4, pathLabel (cherry.σ x) = pathLabel x := by
  intro x
  rw [cherry_σ]
  fin_cases x <;> decide

/-- The label `pathLabel` changes by `1` along the edges of the path, in absolute value. -/
theorem pathLabel_cherry_α :
    ∀ x : Fin 4, |pathLabel (cherry.α x) - pathLabel x| = 1 := by
  intro x
  rw [cherry_α]
  fin_cases x <;> decide

/-- The opening of the path of two edges with the labels `0`, `1`, `2`. -/
noncomputable def openedPath : CombinatorialMap {x : Fin 4 // x ∈ openingDarts cherry pathLabel} :=
  cherry.cvsOpening pathLabel isQuadrangulation_cherry pathLabel_cherry_σ pathLabel_cherry_α

/-- The dart `1` of the path, the ascending dart of the edge from label `0` to label `1`. -/
def dartOne : {x : Fin 4 // x ∈ openingDarts cherry pathLabel} :=
  ⟨1, by rw [mem_openingDarts_iff, cherry_α]; decide⟩

/-- The dart `2` of the path, the ascending dart of the edge from label `1` to label `2`. -/
def dartTwo : {x : Fin 4 // x ∈ openingDarts cherry pathLabel} :=
  ⟨2, by rw [mem_openingDarts_iff, cherry_α]; decide⟩

private theorem eq_dartOne_or_dartTwo
    (x : {x : Fin 4 // x ∈ openingDarts cherry pathLabel}) :
    x = dartOne ∨ x = dartTwo := by
  rcases x with ⟨d, hd⟩
  fin_cases d
  · exfalso
    simp [pathLabel, cherry_α, swap_apply_def] at hd
  · left; rfl
  · right; rfl
  · exfalso
    simp [pathLabel, cherry_α, swap_apply_def] at hd

private theorem dartOne_val : (dartOne : Fin 4) = 1 := rfl

private theorem dartTwo_val : (dartTwo : Fin 4) = 2 := rfl

private theorem facePerm_iterate_apply (k : ℕ) (x : Fin 4) :
    cherry.facePerm^[k] x = (finRotate 4)^[k] x := by
  rw [isContourMap_cherry.facePerm_eq]

private theorem mem_openingDarts_cherry (x : Fin 4) :
    x ∈ openingDarts cherry pathLabel ↔ x = 1 ∨ x = 2 := by
  rw [mem_openingDarts_iff, cherry_α]
  fin_cases x <;> decide

private theorem facePerm_iterate_mem_iff (k : ℕ) (x : Fin 4) :
    cherry.facePerm^[k] x ∈ openingDarts cherry pathLabel ↔
      (finRotate 4)^[k] x = 1 ∨ (finRotate 4)^[k] x = 2 := by
  rw [facePerm_iterate_apply, mem_openingDarts_cherry]

private theorem positiveReturnTime_one :
    positiveReturnTime cherry.facePerm (openingDarts cherry pathLabel) dartOne = 1 := by
  refine (positiveReturnTime_eq_coe_iff (T := cherry.facePerm) (A := openingDarts cherry pathLabel)
    (x := (dartOne : Fin 4)) (n := 1) one_pos).2 ?_
  constructor
  · rw [dartOne_val, facePerm_iterate_mem_iff]
    decide
  · intro i _ hi1
    omega

private theorem inducedMap_one :
    inducedMap cherry.facePerm (openingDarts cherry pathLabel) dartOne = 2 := by
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq positiveReturnTime_one,
    dartOne_val, facePerm_iterate_apply]
  decide

private theorem positiveReturnTime_two :
    positiveReturnTime cherry.facePerm (openingDarts cherry pathLabel) dartTwo = 3 := by
  refine (positiveReturnTime_eq_coe_iff (T := cherry.facePerm) (A := openingDarts cherry pathLabel)
    (x := (dartTwo : Fin 4)) (n := 3) (by decide)).2 ?_
  constructor
  · rw [dartTwo_val, facePerm_iterate_mem_iff]
    decide
  · intro i _ hi3
    interval_cases i
    · rw [dartTwo_val, facePerm_iterate_mem_iff]
      decide
    · rw [dartTwo_val, facePerm_iterate_mem_iff]
      decide

private theorem inducedMap_two :
    inducedMap cherry.facePerm (openingDarts cherry pathLabel) dartTwo = 1 := by
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq positiveReturnTime_two,
    dartTwo_val, facePerm_iterate_apply]
  decide

private theorem openedPath_α_one : openedPath.α dartOne = dartTwo := by
  apply Subtype.ext
  rw [openedPath, coe_cvsOpening_α_apply]
  exact inducedMap_one

private theorem openedPath_α_two : openedPath.α dartTwo = dartOne := by
  apply Subtype.ext
  rw [openedPath, coe_cvsOpening_α_apply]
  exact inducedMap_two

private theorem openedPath_edgeCount : openedPath.edgeCount = 1 := by
  rw [openedPath, edgeCount_cvsOpening, isContourMap_cherry.faceCount_eq_one two_ne_zero]

private theorem cvsOpeningLabel_dartOne :
    cvsOpeningLabel cherry pathLabel dartOne = 1 := by
  rw [cvsOpeningLabel_apply, dartOne_val, cherry_α]
  decide

private theorem cvsOpeningLabel_dartTwo :
    cvsOpeningLabel cherry pathLabel dartTwo = 2 := by
  rw [cvsOpeningLabel_apply, dartTwo_val, cherry_α]
  decide

/-- The path of two edges with vertex labels `0`, `1`, `2` opens to one edge with labels `1` and
`2`. -/
theorem cvsOpening_cherry :
    openedPath.edgeCount = 1 ∧
      (∀ x, x = dartOne ∨ x = dartTwo) ∧
      openedPath.α dartOne = dartTwo ∧ openedPath.α dartTwo = dartOne ∧
      cvsOpeningLabel cherry pathLabel dartOne = 1 ∧
      cvsOpeningLabel cherry pathLabel dartTwo = 2 :=
  ⟨openedPath_edgeCount, eq_dartOne_or_dartTwo, openedPath_α_one, openedPath_α_two,
    cvsOpeningLabel_dartOne, cvsOpeningLabel_dartTwo⟩

end TauCeti.Examples.OpeningMap
