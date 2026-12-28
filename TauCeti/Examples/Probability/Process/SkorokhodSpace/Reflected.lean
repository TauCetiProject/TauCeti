/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.Aldous
public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Examples.Probability.Process.SkorokhodSpace.Extrema

/-!
# Examples: first passage below a level, reflection and running infimum of explicit paths

For the descending path `t ↦ -t` of the half-line:

* its first-passage time strictly below the level `-a` is `max a 0` for every real `a`; in
  particular it is `0` for `a = -1`, since the path starts at `0 < 1`, and for `a = 0`, since
  `-t < 0` at every `t > 0`;
* for `a ≥ 0` it equals `-a` at this time;
* its reflection at its running infimum is the zero path.

Two paths show that the conditions on the jump and on the initial value in
`TauCeti.Cadlag.apply_firstPassageBelow` are needed:

* the path `-2 · 1_{[1, ∞)}`, an instance of `TauCeti.Examples.Aldous.jumpPath`, passes below `-1`
  at time `1` by a negative jump, to the value `-2`;
* the constant path `-2` has no jump, but it starts below `-1`: it passes below `-1` at time `0`,
  where its value is `-2`.

A negative jump can make the running infimum jump, and a positive jump does not:

* the path `-1_{[1, ∞)}` is its own running infimum, which is discontinuous at time `1`;
* the path `1_{[1, ∞)}` is discontinuous at time `1`, and its running infimum is continuous.
-/

public section

open TauCeti.Cadlag TauCeti.Examples.SkorokhodFiniteDimensional
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.CadlagReflected

/-- The path `t ↦ -t`. -/
noncomputable def descendingPath : Cadlag ℝ :=
  ofContinuous ⟨fun t : ℝ≥0 ↦ -(t : ℝ), by fun_prop⟩

@[simp] theorem descendingPath_apply (t : ℝ≥0) : descendingPath t = -(t : ℝ) := by
  simp [descendingPath]

/-- The running infimum of `t ↦ -t` at time `t` is `-t`. -/
theorem runningInf_descendingPath_apply (t : ℝ≥0) : runningInf descendingPath t = -(t : ℝ) := by
  refine le_antisymm ?_ ?_
  · simpa only [descendingPath_apply] using
      (runningInf_le (x := descendingPath) (s := t) (t := t) le_rfl)
  · rw [le_runningInf_iff]
    intro s hs
    rw [descendingPath_apply]
    exact neg_le_neg (NNReal.coe_le_coe.2 hs)

/-- The reflected path of `t ↦ -t` vanishes at every time. -/
theorem reflected_descendingPath_apply (t : ℝ≥0) : reflected descendingPath t = 0 := by
  rw [reflected_apply, runningInf_descendingPath_apply, descendingPath_apply]
  ring

/-- The reflected path of `t ↦ -t` is the zero path. -/
theorem reflected_descendingPath : reflected descendingPath = const 0 :=
  Cadlag.ext fun t ↦ by simpa using reflected_descendingPath_apply t

/-- The first-passage time of `t ↦ -t` strictly below the level `-a` is `max a 0`, for every
real `a`. -/
theorem firstPassageBelow_descendingPath (a : ℝ) :
    firstPassageBelow a descendingPath = ENNReal.ofReal (max a 0) := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [max_eq_right ha.le, ENNReal.ofReal_zero]
    exact firstPassageBelow_eq_zero_of_apply_zero_lt (by simpa using ha)
  · rw [max_eq_left ha, ← ENNReal.ofNNReal_toNNReal]
    refine firstPassageBelow_eq_coe_of_forall_apply_lt_iff fun s ↦ ?_
    rw [descendingPath_apply, neg_lt_neg_iff, Real.toNNReal_lt_iff_lt_coe ha]

/-- For `a ≥ 0`, the path `t ↦ -t` equals `-a` when it passes below `-a`, since it is continuous and
starts at `0`. -/
example {a : ℝ} (ha : 0 ≤ a) :
    descendingPath (firstPassageBelow a descendingPath).toNNReal = -a := by
  have hc : Continuous descendingPath :=
    (by fun_prop : Continuous fun t : ℝ≥0 ↦ -(t : ℝ)).congr fun t ↦ (descendingPath_apply t).symm
  exact apply_firstPassageBelow hc.continuousWithinAt.leftLim_eq.le (by simpa using ha)
    (by simp [firstPassageBelow_descendingPath])

/-- The path `-2 · 1_{[1, ∞)}` passes below `-1` at time `1`. -/
theorem firstPassageBelow_jumpPath : firstPassageBelow 1 (Aldous.jumpPath (-2) 1) = 1 := by
  refine le_antisymm ?_ (le_firstPassageBelow_iff.2 fun t ht ↦ ?_)
  · simpa using firstPassageBelow_le_of_apply_lt (a := 1) (x := Aldous.jumpPath (-2) 1)
      (t := 1) (by norm_num)
  · by_contra! hlt
    rw [Aldous.jumpPath_apply, ite_eq_right (by simpa using hlt)] at ht
    norm_num at ht

/-- Without the condition on negative jumps, `TauCeti.Cadlag.apply_firstPassageBelow` fails: the
path `-2 · 1_{[1, ∞)}` starts at `0` and has the value `-2` when it passes below `-1`. -/
example : -1 ≤ Aldous.jumpPath (-2) 1 0 ∧
    Aldous.jumpPath (-2) 1 (firstPassageBelow 1 (Aldous.jumpPath (-2) 1)).toNNReal = -2 := by
  rw [firstPassageBelow_jumpPath]
  norm_num

/-- Without the condition on the initial value, `TauCeti.Cadlag.apply_firstPassageBelow` fails: the
constant path `-2` is continuous and passes below `-1` at time `0`, where its value is `-2`. -/
example : firstPassageBelow 1 (const (-2)) = 0 ∧
    const (-2 : ℝ) (firstPassageBelow 1 (const (-2))).toNNReal = -2 :=
  ⟨firstPassageBelow_eq_zero_of_apply_zero_lt (by norm_num), by simp⟩

/-- The path `-1_{[1, ∞)}` jumps down at time `1`, and its running infimum, which is the path
itself, is discontinuous there. -/
example : runningInf (negPath (unitStep 1)) = negPath (unitStep 1) ∧
    ¬ContinuousAt (runningInf (negPath (unitStep 1))) 1 := by
  simpa [CadlagExtrema.runningSup_unitStep] using not_continuousAt_unitStep one_pos

/-- The path `1_{[1, ∞)}` jumps up at time `1`, and its running infimum is continuous. -/
example : ¬ContinuousAt (unitStep 1) 1 ∧ Continuous (runningInf (unitStep 1)) :=
  ⟨not_continuousAt_unitStep one_pos, continuous_runningInf_of_forall_leftLim_le fun _ ↦
    ((runningSup_eq_self_iff _).1 (CadlagExtrema.runningSup_unitStep 1)).leftLim_le le_rfl⟩

end TauCeti.Examples.CadlagReflected
