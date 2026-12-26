/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected

/-!
# Examples: first passage below and reflection of the path `t ↦ -t`

For the descending path `t ↦ -t` of the half-line:

* its first-passage time strictly below the level `-a` is `max a 0` for every real `a`; in
  particular it is `0` for `a = -1`, since the path starts at `0 < 1`, and for `a = 0`, since
  `-t < 0` at every `t > 0`;
* its reflection at its running infimum is the zero path.
-/

public section

open TauCeti.Cadlag
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.CadlagReflected

/-- The path `t ↦ -t`. -/
noncomputable def descendingPath : Cadlag ℝ :=
  ofContinuous ⟨fun t : ℝ≥0 ↦ -(t : ℝ), by fun_prop⟩

@[simp] theorem descendingPath_apply (t : ℝ≥0) : descendingPath t = -(t : ℝ) := by
  simp [descendingPath]

/-- The running infimum of `t ↦ -t` at time `t` is `-t`. -/
theorem runningInf_descendingPath (t : ℝ≥0) : runningInf descendingPath t = -(t : ℝ) := by
  refine le_antisymm ?_ ?_
  · simpa only [descendingPath_apply] using
      (runningInf_le (x := descendingPath) (s := t) (t := t) le_rfl)
  · rw [le_runningInf_iff]
    intro s hs
    rw [descendingPath_apply]
    exact neg_le_neg (NNReal.coe_le_coe.2 hs)

/-- The reflected path of `t ↦ -t` vanishes at every time. -/
theorem reflected_descendingPath (t : ℝ≥0) : reflected descendingPath t = 0 := by
  rw [reflected_apply, runningInf_descendingPath, descendingPath_apply]
  ring

/-- The reflected path of `t ↦ -t` is the zero path. -/
theorem reflected_descendingPath_eq : reflected descendingPath = const 0 :=
  Cadlag.ext fun t ↦ by simpa using reflected_descendingPath t

/-- The first-passage time of `t ↦ -t` strictly below the level `-a` is `max a 0`, for every
real `a`. -/
theorem firstPassageBelow_descendingPath (a : ℝ) :
    firstPassageBelow a descendingPath = ENNReal.ofReal (max a 0) := by
  rw [firstPassageBelow_def]
  rcases lt_or_ge a 0 with ha | ha
  · rw [max_eq_right ha.le, ENNReal.ofReal_zero]
    exact firstPassage_eq_zero_of_lt_apply_zero (by simp [descendingPath_apply, negPath_apply, ha])
  · rw [max_eq_left ha]
    change firstPassage a (negPath descendingPath) = (Real.toNNReal a : ℝ≥0∞)
    refine firstPassage_eq_coe_of_forall_lt_apply_iff (a := a)
      (x := negPath descendingPath) (t := Real.toNNReal a) fun s ↦ ?_
    simp [negPath_apply, descendingPath_apply, Real.toNNReal_lt_iff_lt_coe ha]

end TauCeti.Examples.CadlagReflected
