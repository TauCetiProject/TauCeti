/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Path

/-!
# Examples of Vervaat transforms of interpolated Łukasiewicz paths

The words `[0, 1]` and `[1, 0]` are the two rotations of the depth-first word `[1, 0]` of the plane
tree with two vertices.

* The path of `[0, 1]` is `0, -1, -1`, its Vervaat index is `1`, and the rotated word is `[1, 0]`,
  with path `0, 0, -1`. The Vervaat transform of the interpolated path is the tent
  `t ↦ 1 / 2 - |t - 1 / 2|`. This is the interpolation of `0, 0, -1` plus `t`; without the linear
  term the right side would end at `-1`, while a Vervaat transform ends at `0`.
* The path of `[1, 0]` is `0, 0, -1`. It attains its minimum only at the end point, so its Vervaat
  index is `2`, but the drift-corrected path `0, 1 / 2, 0` first attains its minimum at `0`, not at
  `2 / 2 = 1`. This is why the index is taken modulo the length. The Vervaat transform is the same
  tent, and it is continuous at this path.
-/

public section

open ContinuousMap unitInterval

namespace TauCeti.Examples.InterpolatedPath

/-- The path of `[0, 1]` is `0, -1, -1`. -/
example : (List.range 3).map ([0, 1] : List ℕ).lukasiewiczPath = [0, -1, -1] := by
  simp [List.range_succ]

/-- The path of `[1, 0]` is `0, 0, -1`. -/
example : (List.range 3).map ([1, 0] : List ℕ).lukasiewiczPath = [0, 0, -1] := by
  simp [List.range_succ]

/-- The Vervaat index of `[0, 1]` is `1`. -/
theorem vervaatIndex_zero_one : ([0, 1] : List ℕ).vervaatIndex = 1 :=
  (List.vervaatIndex_eq_iff (by simp)).2 ⟨le_rfl, by simp, fun j _ _ ↦ by omega, fun j h₁ h₂ ↦ by
    replace h₂ : j ≤ 2 := by simpa using h₂
    interval_cases j <;> simp⟩

/-- The Vervaat index of `[1, 0]` is its length `2`. -/
theorem vervaatIndex_one_zero : ([1, 0] : List ℕ).vervaatIndex = 2 :=
  (List.isForestCode_one_iff_vervaatIndex_eq_length (w := [1, 0]) (by simp)).1 (by simp)

/-- The interpolated path `0, 0, -1` of `[1, 0]`, plus `t ↦ t`, is a tent. -/
theorem interpolate_one_zero_add (t : I) :
    interpolate 2 (fun k ↦ (([1, 0] : List ℕ).lukasiewiczPath k : ℝ)) t + t =
      1 / 2 - |(t : ℝ) - 1 / 2| := by
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [interpolate_apply_of_mem_Icc (k := 0) _ ⟨by simp [nonneg t], by norm_num; linarith⟩,
      abs_of_nonpos (by linarith)]
    simp
  · rw [interpolate_apply_of_mem_Icc (k := 1) _
      ⟨by norm_num; linarith, by norm_num; linarith [le_one t]⟩, abs_of_nonneg (by linarith)]
    simp
    ring

/-- The drift-corrected interpolated path of `[1, 0]` is a tent. -/
theorem driftCorrected_interpolate_one_zero (t : I) :
    driftCorrected (interpolate 2 fun k ↦ (([1, 0] : List ℕ).lukasiewiczPath k : ℝ)) t =
      1 / 2 - |(t : ℝ) - 1 / 2| := by
  rw [← interpolate_one_zero_add]
  simp

/-- The Vervaat transform is continuous at the interpolated path of `[1, 0]`: the only minimum time
of the tent in `[0, 1)` is `0`. -/
theorem continuousAt_vervaat_interpolate_one_zero :
    ContinuousAt vervaat (interpolate 2 fun k ↦ (([1, 0] : List ℕ).lukasiewiczPath k : ℝ)) := by
  refine continuousAt_vervaat_of_unique_min ?_
  have hzero {s : I} (hs : (s : ℝ) < 1) (hmin : 1 / 2 - |(s : ℝ) - 1 / 2| ≤ 0) : (s : ℝ) = 0 := by
    cases abs_cases ((s : ℝ) - 1 / 2) <;> linarith [nonneg s]
  simp only [driftCorrected_interpolate_one_zero]
  exact fun s hs t ht ↦ Subtype.ext <|
    (hzero hs.1 (by simpa using hs.2 0)).trans (hzero ht.1 (by simpa using ht.2 0)).symm

/-- The Vervaat transform of the interpolated path `0, -1, -1` of `[0, 1]` is the tent. -/
example (t : I) :
    vervaat (interpolate 2 fun k ↦ (([0, 1] : List ℕ).lukasiewiczPath k : ℝ)) t =
      1 / 2 - |(t : ℝ) - 1 / 2| := by
  have h := vervaat_interpolate_lukasiewiczPath (w := [0, 1]) (c := 1) (by simp) zero_le_one
  rw [← interpolate_one_zero_add]
  simpa [vervaatIndex_zero_one] using DFunLike.congr_fun h t

/-- The Vervaat transform of the interpolated path `0, 0, -1` of `[1, 0]` is the same tent. -/
example (t : I) :
    vervaat (interpolate 2 fun k ↦ (([1, 0] : List ℕ).lukasiewiczPath k : ℝ)) t =
      1 / 2 - |(t : ℝ) - 1 / 2| := by
  have h := vervaat_interpolate_lukasiewiczPath (w := [1, 0]) (c := 1) (by simp) zero_le_one
  rw [← interpolate_one_zero_add]
  simpa [vervaatIndex_one_zero] using DFunLike.congr_fun h t

/-- The drift-corrected path of `[1, 0]` first attains its minimum at `0`, although the Vervaat
index of `[1, 0]` is its length. -/
example : firstArgmin (driftCorrected
    (interpolate 2 fun k ↦ (([1, 0] : List ℕ).lukasiewiczPath k : ℝ))) = 0 := by
  have h := natCast_mul_firstArgmin_driftCorrected_interpolate_lukasiewiczPath
    (w := [1, 0]) (c := 1) (by simp) zero_lt_one
  simpa [vervaatIndex_one_zero] using h

end TauCeti.Examples.InterpolatedPath
