/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.ContourMap
public import TauCeti.Combinatorics.CombinatorialMap.Mobile

/-!
# Examples of labelled mobile maps

* The mobile `node [leaf, node [leaf]]` with all labels `0` is a labelled mobile map rooted at the
  dart `0`.
* Around a black vertex of degree `3`, the labels `0, 2, 1` of its white neighbours in rotation
  order are allowed: each label is at least the previous one minus `1`. The labels `0, 1, 2` are
  not, because `2 - 1 ≤ 0` fails.
-/

public section

namespace TauCeti.Examples.Mobile

open Equiv PlaneTree CombinatorialMap

/-- The plane tree `node [leaf, node [leaf]]`: a white root with a black leaf and a black child
which has one white leaf. -/
def mobileTree : PlaneTree Unit := node () [leaf (), node () [leaf ()]]

/-- The plane tree `node [node [leaf, leaf]]`: a white root whose only child is a black vertex of
degree `3` with two white leaf children. -/
def threeValentTree : PlaneTree Unit := node () [node () [leaf (), leaf ()]]

/-- The contour map of `mobileTree`, with rotation and edge involution read from the contour
walk. The edge involution pairs `0 ↔ 1`, `2 ↔ 5` and `3 ↔ 4`. -/
def mobileMap : CombinatorialMap (Fin (2 * 3)) :=
  ofFacePerm (finRotate (2 * 3)) (swap 0 1 * swap 2 5 * swap 3 4)
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The contour map of `threeValentTree`. The edge involution pairs `0 ↔ 5`, `1 ↔ 2` and
`3 ↔ 4`. -/
def threeValentMap : CombinatorialMap (Fin (2 * 3)) :=
  ofFacePerm (finRotate (2 * 3)) (swap 0 5 * swap 1 2 * swap 3 4)
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The addresses at which the darts of `mobileMap` start, indexed by the step of the contour
walk. -/
def mobileAddr : List (List ℕ) := [[], [1], [], [2], [2, 1], [2], []]

/-- The addresses at which the darts of `threeValentMap` start, indexed by the step of the contour
walk. -/
def threeValentAddr : List (List ℕ) := [[], [1], [1, 1], [1], [1, 2], [1], []]

/-- At each step of the walk around `mobileTree`, the address is the corresponding entry of
`mobileAddr`. -/
theorem contourAddr_mobileTree (i : ℕ) :
    mobileTree.contourAddr i = mobileAddr.getD i [] := by
  rcases lt_or_ge i 7 with hi | hi
  · interval_cases i <;> simp [mobileAddr, mobileTree, leaf_def, contourAddr_def]
  · rw [contourAddr_eq_nil_of_le mobileTree (by simp [mobileTree]; omega)]
    exact (List.getD_eq_default mobileAddr [] (n := i) (by simp [mobileAddr]; omega)).symm

/-- At each step of the walk around `threeValentTree`, the address is the corresponding entry of
`threeValentAddr`. -/
theorem contourAddr_threeValentTree (i : ℕ) :
    threeValentTree.contourAddr i = threeValentAddr.getD i [] := by
  rcases lt_or_ge i 7 with hi | hi
  · interval_cases i <;> simp [threeValentAddr, threeValentTree, leaf_def, contourAddr_def]
  · rw [contourAddr_eq_nil_of_le threeValentTree (by simp [threeValentTree]; omega)]
    exact (List.getD_eq_default threeValentAddr [] (n := i)
      (by simp [threeValentAddr]; omega)).symm

/-- `mobileMap` is the contour map of `mobileTree`. -/
theorem isContourMap_mobileTree : mobileTree.IsContourMap mobileMap where
  size_eq := by simp [mobileTree]
  facePerm_eq := by rw [mobileMap, facePerm_ofFacePerm]
  contourAddr_α i := by
    have h₁ := contourAddr_mobileTree (mobileMap.α i)
    have h₂ := contourAddr_mobileTree ((i : ℕ) + 1)
    rw [h₁, h₂, mobileMap, ofFacePerm_α]
    fin_cases i <;> decide

/-- `threeValentMap` is the contour map of `threeValentTree`. -/
theorem isContourMap_threeValentTree : threeValentTree.IsContourMap threeValentMap where
  size_eq := by simp [threeValentTree]
  facePerm_eq := by rw [threeValentMap, facePerm_ofFacePerm]
  contourAddr_α i := by
    have h₁ := contourAddr_threeValentTree (threeValentMap.α i)
    have h₂ := contourAddr_threeValentTree ((i : ℕ) + 1)
    rw [h₁, h₂, threeValentMap, ofFacePerm_α]
    fin_cases i <;> decide

/-- A dart is white when the address at which it starts has even depth. -/
def white (t : PlaneTree Unit) (i : Fin (2 * 3)) : Bool :=
  decide ((t.contourAddr i).length % 2 = 0)

/-- The white darts of `mobileMap` are `0, 2, 4`. -/
theorem white_mobileMap (i : Fin (2 * 3)) :
    white mobileTree i = ![(true : Bool), false, true, false, true, false] i := by
  rw [white, contourAddr_mobileTree i]
  fin_cases i <;> decide

/-- The white darts of `threeValentMap` are `0, 2, 4`. -/
theorem white_threeValentMap (i : Fin (2 * 3)) :
    white threeValentTree i = ![(true : Bool), false, true, false, true, false] i := by
  rw [white, contourAddr_threeValentTree i]
  fin_cases i <;> decide

/-- The mobile `node [leaf, node [leaf]]` with all labels `0` is a labelled mobile map rooted at
the dart `0`. -/
theorem isMobileMap_mobileTree : mobileMap.IsMobileMap (white mobileTree) (fun _ ↦ 0) 0 := by
  refine ⟨isContourMap_mobileTree.isTree (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    simp only [white]
    rw [isContourMap_mobileTree.contourAddr_σ]
  · intro d
    rw [white_mobileMap, white_mobileMap]
    fin_cases d <;> simp [mobileMap, ofFacePerm_α, swap_apply_def]
  · rw [white_mobileMap]
    decide
  · intro d _
    rfl
  · intro d _
    rfl
  · rfl
  · intro d _
    omega

/-- A black vertex of degree `3` whose white neighbours carry the labels `0, 2, 1` in rotation
order is allowed. -/
theorem isMobileMap_threeValent_021 :
    threeValentMap.IsMobileMap (white threeValentTree) ![0, 0, 2, 0, 1, 0] 0 := by
  refine ⟨isContourMap_threeValentTree.isTree (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    simp only [white]
    rw [isContourMap_threeValentTree.contourAddr_σ]
  · intro d
    rw [white_threeValentMap, white_threeValentMap]
    fin_cases d <;> simp [threeValentMap, ofFacePerm_α, swap_apply_def]
  · rw [white_threeValentMap]
    decide
  · intro d hd
    fin_cases d <;> simp [white_threeValentMap, threeValentMap, ofFacePerm_σ, swap_apply_def]
      at hd ⊢
  · intro d hd
    fin_cases d <;> simp [white_threeValentMap] at hd ⊢
  · rfl
  · intro d hd
    fin_cases d <;> simp [white_threeValentMap, threeValentMap, ofFacePerm_α, ofFacePerm_σ,
      swap_apply_def] at hd ⊢

/-- A black vertex of degree `3` whose white neighbours carry the labels `0, 1, 2` in rotation
order is not allowed. -/
theorem not_isMobileMap_threeValent_012 :
    ¬ threeValentMap.IsMobileMap (white threeValentTree) ![0, 0, 1, 0, 2, 0] 0 := by
  intro h
  have hd := h.sub_one_le 3 (by simp [white_threeValentMap])
  simp [threeValentMap, ofFacePerm_α, ofFacePerm_σ, swap_apply_def] at hd

end TauCeti.Examples.Mobile
