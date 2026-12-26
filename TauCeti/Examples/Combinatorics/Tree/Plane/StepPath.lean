/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Tree.Plane.StepPath
import TauCeti.Examples.Combinatorics.Tree.Plane.Interpolated.Path

/-!
# Examples of Vervaat transforms of Łukasiewicz step paths

* The word `1, 0, 2, 0, 1` has the Łukasiewicz path `0, 0, -1, 0, -1, -1`, whose first minimum is at
  the index `2`. The Vervaat transform of its step path is the step path of `2, 0, 1, 1, 0`, which
  codes a plane tree.
* The word `1, 0` codes a plane tree: the first minimum of its path is at the last index, and the
  transform fixes its step path.
* The condition that the letters add up to less than the length is needed: the path of the word
  `1, 2, 0` is `0, 0, 1, 0`, which is nonnegative. The Vervaat transform fixes its step path, while
  rotating at the first minimum over positive indices, at `1`, gives the path `0, 1, 0, 0`.
-/

open TauCeti.CadlagUnit TauCeti.Examples.InterpolatedPath
open scoped NNReal

/-- The word `1, 0, 2, 0, 1` is rotated by two steps, and the rotated word codes a tree. -/
example : vervaat (unitStepPath 5 fun j ↦ (([1, 0, 2, 0, 1] : List ℕ).lukasiewiczPath j : ℝ)) =
      unitStepPath 5 (fun j ↦ (([2, 0, 1, 1, 0] : List ℕ).lukasiewiczPath j : ℝ)) ∧
    ([2, 0, 1, 1, 0] : List ℕ).IsForestCode 1 := by
  have h : ([1, 0, 2, 0, 1] : List ℕ).vervaatIndex = 2 := by
    refine (List.vervaatIndex_eq_iff (by simp)).2
      ⟨by simp, by simp, fun j _ _ ↦ ?_, fun j _ hj ↦ ?_⟩
    · interval_cases j
      simp
    · replace hj : j ≤ 5 := by simpa using hj
      interval_cases j <;> simp
  constructor
  · simpa [h] using
      vervaat_unitStepPath_lukasiewiczPath (w := [1, 0, 2, 0, 1]) (by simp) zero_le_one
  · simp

/-- For the word `1, 0`, which codes a tree, the first minimum is at the last index, and the
transform fixes the step path. -/
example : vervaat (unitStepPath 2 fun j ↦ (([1, 0] : List ℕ).lukasiewiczPath j : ℝ)) =
    unitStepPath 2 fun j ↦ (([1, 0] : List ℕ).lukasiewiczPath j : ℝ) := by
  simpa [vervaatIndex_one_zero] using
    vervaat_unitStepPath_lukasiewiczPath (w := [1, 0]) (by simp) zero_le_one

/-- For the word `1, 2, 0`, whose letters add up to its length, the Vervaat transform of the step
path is not the step path of the word rotated at its Vervaat index. -/
example : vervaat (unitStepPath 3 fun j ↦ (([1, 2, 0] : List ℕ).lukasiewiczPath j : ℝ)) ≠
    unitStepPath 3 fun j ↦ ((([1, 2, 0] : List ℕ).rotate
      ([1, 2, 0] : List ℕ).vervaatIndex).lukasiewiczPath j : ℝ) := by
  have hindex : ([1, 2, 0] : List ℕ).vervaatIndex = 1 := by
    refine (List.vervaatIndex_eq_iff (by simp)).2 ⟨by simp, by simp, fun j _ _ ↦ by omega,
      fun j _ hj ↦ ?_⟩
    replace hj : j ≤ 3 := by simpa using hj
    interval_cases j <;> simp
  have hfix := vervaat_unitStepPath (k := 3) (i := 0)
    (w := fun j ↦ (([1, 2, 0] : List ℕ).lukasiewiczPath j : ℝ)) (by simp) (by simp)
    fun j _ hj ↦ by interval_cases j <;> simp
  intro h
  rw [Nat.cast_ofNat, h] at hfix
  have hfloor : ⌊((3 : ℝ≥0) : ℝ) * (1 / 3)⌋₊ = 1 := by norm_num
  have h1 := congrArg (fun f : TauCeti.CadlagUnit ℝ ↦ f ⟨1 / 3, by norm_num, by norm_num⟩) hfix
  simp only [unitStepPath_apply_eq_natFloor_coe, hfloor, hindex] at h1
  norm_num at h1
