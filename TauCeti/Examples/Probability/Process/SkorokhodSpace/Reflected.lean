/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Examples.Probability.Process.SkorokhodSpace.Extrema

/-!
# Examples: first passage below, reflection and running infimum of explicit paths

For the descending path `t ↦ -t` of the half-line:

* its first-passage time strictly below the level `-a` is `max a 0` for every real `a`; in
  particular it is `0` for `a = -1`, since the path starts at `0 < 1`, and for `a = 0`, since
  `-t < 0` at every `t > 0`;
* its reflection at its running infimum is the zero path.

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
