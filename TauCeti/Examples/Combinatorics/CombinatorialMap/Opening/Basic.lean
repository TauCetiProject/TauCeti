/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Opening.Basic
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
@[expose] def cherryLabel : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 2

/-- The label `cherryLabel` is constant under the rotation of `cherry`. -/
theorem cherryLabel_σ :
    ∀ x : Fin 4, cherryLabel (cherry.σ x) = cherryLabel x := by
  intro x
  rw [cherry_σ]
  fin_cases x <;> decide

/-- The label `cherryLabel` changes by `1` along the edges of `cherry`, in absolute value. -/
theorem cherryLabel_α :
    ∀ x : Fin 4, |cherryLabel (cherry.α x) - cherryLabel x| = 1 := by
  intro x
  rw [cherry_α]
  fin_cases x <;> decide

/-- The opening of the path of two edges with the labels `0`, `1`, `2`. -/
noncomputable def openedCherry :
    CombinatorialMap {x : Fin 4 // x ∈ openingDarts cherry cherryLabel} :=
  cherry.cvsOpening cherryLabel isQuadrangulation_cherry cherryLabel_σ cherryLabel_α

/-- The dart `1` of the path, the ascending dart of the edge from label `0` to label `1`. -/
def dartOne : {x : Fin 4 // x ∈ openingDarts cherry cherryLabel} :=
  ⟨1, by rw [mem_openingDarts_iff, cherry_α]; decide⟩

/-- The dart `2` of the path, the ascending dart of the edge from label `1` to label `2`. -/
def dartTwo : {x : Fin 4 // x ∈ openingDarts cherry cherryLabel} :=
  ⟨2, by rw [mem_openingDarts_iff, cherry_α]; decide⟩

private theorem eq_dartOne_or_dartTwo
    (x : {x : Fin 4 // x ∈ openingDarts cherry cherryLabel}) :
    x = dartOne ∨ x = dartTwo := by
  rcases x with ⟨d, hd⟩
  fin_cases d
  · exfalso
    simp [cherryLabel, cherry_α, swap_apply_def] at hd
  · left; rfl
  · right; rfl
  · exfalso
    simp [cherryLabel, cherry_α, swap_apply_def] at hd

private theorem dartOne_val : (dartOne : Fin 4) = 1 := rfl

private theorem dartTwo_val : (dartTwo : Fin 4) = 2 := rfl

private theorem openedCherry_α_one : openedCherry.α dartOne = dartTwo :=
  (eq_dartOne_or_dartTwo _).resolve_left (openedCherry.α_free dartOne)

private theorem openedCherry_α_two : openedCherry.α dartTwo = dartOne :=
  (eq_dartOne_or_dartTwo _).resolve_right (openedCherry.α_free dartTwo)

private theorem openedCherry_edgeCount : openedCherry.edgeCount = 1 := by
  rw [openedCherry, edgeCount_cvsOpening, isContourMap_cherry.faceCount_eq_one two_ne_zero]

private theorem cvsOpeningLabel_dartOne :
    cvsOpeningLabel cherry cherryLabel dartOne = 1 := by
  rw [cvsOpeningLabel_apply, dartOne_val, cherry_α]
  decide

private theorem cvsOpeningLabel_dartTwo :
    cvsOpeningLabel cherry cherryLabel dartTwo = 2 := by
  rw [cvsOpeningLabel_apply, dartTwo_val, cherry_α]
  decide

/-- The path of two edges with vertex labels `0`, `1`, `2` opens to one edge with labels `1` and
`2`. -/
theorem cvsOpening_cherry :
    openedCherry.edgeCount = 1 ∧
      (∀ x, x = dartOne ∨ x = dartTwo) ∧
      openedCherry.α dartOne = dartTwo ∧ openedCherry.α dartTwo = dartOne ∧
      cvsOpeningLabel cherry cherryLabel dartOne = 1 ∧
      cvsOpeningLabel cherry cherryLabel dartTwo = 2 :=
  ⟨openedCherry_edgeCount, eq_dartOne_or_dartTwo, openedCherry_α_one, openedCherry_α_two,
    cvsOpeningLabel_dartOne, cvsOpeningLabel_dartTwo⟩

end TauCeti.Examples.OpeningMap
