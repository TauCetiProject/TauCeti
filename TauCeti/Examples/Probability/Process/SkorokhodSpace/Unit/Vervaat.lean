/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.Topology.ContinuousMap.Vervaat
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Vervaat

/-!
# Examples of Vervaat transforms of càdlàg paths

The Vervaat transform `TauCeti.CadlagUnit.vervaat` is computed on step paths of partial sums. For
the increments `-1, 1, -1`, whose partial sums `0, -1, 0, -1` first reach their minimum at the index
`1`, it is the step path of the rotated increments `1, -1, -1`. For the increments `1, -2`, the
first minimum is at the last index and the transform fixes the path.

Two examples show that hypotheses are needed:

* in `TauCeti.CadlagUnit.vervaat_unitStepPath_sum_take`, the scale `B` cannot be negative: with the
  increments `-1, 1` and `B = -1` the transform fixes the path, although the partial sums first
  reach their minimum at the index `1`;
* in `TauCeti.CadlagUnit.continuousAt_vervaat`, the time at which the path reaches its infimum must
  be unique: the transform is not continuous at the path
  `TauCeti.Examples.Vervaat.twoValleys 0`, which has two minimum times.
-/

open scoped NNReal

namespace TauCeti.CadlagUnit

/-- The increments `-1, 1, -1` are rotated by one step. -/
example : vervaat (unitStepPath 3 fun j ↦ (([-1, 1, -1] : List ℝ).take j).sum) =
    unitStepPath 3 fun j ↦ (([1, -1, -1] : List ℝ).take j).sum := by
  simpa using vervaat_unitStepPath_sum_take (x := [-1, 1, -1]) (i := 1) zero_le_one
    (fun j hj ↦ by interval_cases j; simp) fun j _ hj ↦ by
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> simp

/-- The step path of the increments `1, -1, -1` has the values `0, 1, 0, -1`. -/
example : unitStepPath 3 (fun j ↦ (([1, -1, -1] : List ℝ).take j).sum) =
    unitStepPath 3 fun j ↦ [0, 1, 0, -1].getD j 0 :=
  unitStepPath_congr fun j hj ↦ by
    have hj : j ≤ 3 := by exact_mod_cast hj
    interval_cases j <;> simp

/-- The increments `1, -2` have their first minimum at the last index, and the path is fixed. -/
example : vervaat (unitStepPath 2 fun j ↦ (([1, -2] : List ℝ).take j).sum) =
    unitStepPath 2 fun j ↦ (([1, -2] : List ℝ).take j).sum := by
  simpa using vervaat_unitStepPath_sum_take (x := [1, -2]) (i := 2) zero_le_one
    (fun j hj ↦ by interval_cases j <;> norm_num) fun j _ hj ↦ by
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j
      simp

/-- With the negative scale `-1`, the path of the increments `-1, 1` has the values `0, 1, 0`. It
first reaches its infimum at time `0`, and the transform fixes it. -/
example : vervaat (unitStepPath 2 fun j ↦ (([-1, 1] : List ℝ).take j).sum / (-1)) =
    unitStepPath 2 fun j ↦ (([-1, 1] : List ℝ).take j).sum / (-1) := by
  have h := vervaat_unitStepPath (k := 2) (i := 0)
    (w := fun j ↦ (([-1, 1] : List ℝ).take j).sum / (-1)) (by simp) (by simp)
    fun j _ hj ↦ by interval_cases j <;> simp
  rw [Nat.cast_ofNat] at h
  rw [h]
  refine unitStepPath_congr fun j hj ↦ ?_
  have hj : j ≤ 2 := by exact_mod_cast hj
  simp [hj]

/-- With the negative scale `-1`, rotating the increments `-1, 1` at the first minimum of their
partial sums, at the index `1`, does not give the transform: the values `0, -1, 0` are not
`0, 1, 0`. -/
example : unitStepPath 2 (fun j ↦ ((([-1, 1] : List ℝ).rotate 1).take j).sum / (-1)) ≠
    unitStepPath 2 fun j ↦ (([-1, 1] : List ℝ).take j).sum / (-1) := by
  intro h
  have := congrArg (fun f : CadlagUnit ℝ ↦ f ⟨1 / 2, by norm_num, by norm_num⟩) h
  have hfloor : ⌊((2 : ℝ≥0) : ℝ) * (1 / 2)⌋₊ = 1 := by norm_num
  simp only [unitStepPath_apply_eq_natFloor_coe, hfloor] at this
  norm_num at this

/-- The Vervaat transform is not continuous at a path that reaches its infimum at two times. -/
example : ¬ ContinuousAt vervaat (ofContinuous (Examples.Vervaat.twoValleys 0)) := by
  intro h
  refine Examples.Vervaat.not_continuousAt_vervaat_twoValleys
    (isClosedEmbedding_ofContinuous.isInducing.continuousAt_iff.2 ?_)
  have hv (ε : ℝ) : ofContinuous (Examples.Vervaat.twoValleys ε).vervaat =
      vervaat (ofContinuous (Examples.Vervaat.twoValleys ε)) :=
    (vervaat_ofContinuous (by simp [Examples.Vervaat.twoValleys_def])).symm
  simp only [Function.comp_def, hv]
  exact h.comp (f := fun ε ↦ ofContinuous (Examples.Vervaat.twoValleys ε))
    (isClosedEmbedding_ofContinuous.continuous.comp
      Examples.Vervaat.continuous_twoValleys).continuousAt

end TauCeti.CadlagUnit
