/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Examples.Probability.Process.SkorokhodSpace.Unit.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Extrema
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Checks: extrema and the largest jump on the unit interval

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.Unit.Extrema` on
explicit real paths:

* for the path `1_{{1}}` (`finalStep`), which jumps at the final time only, the supremum and the
  largest jump are `1` and the infimum is `0`;
* since these functionals are continuous even at `1_{{1}}`, the restrictions to `[0, 1]` of the
  paths `1_{[1 + 1 / (n + 1), ∞)}` do not tend to that of `1_{[1, ∞)}`, although the paths converge
  on the half-line;
* the constant `2` in the bound on the distance between largest jumps is sharp.
-/

open Filter Function Set TauCeti.Cadlag Topology
open TauCeti.Examples.CadlagExtrema TauCeti.Examples.SkorokhodFiniteDimensional
open TauCeti.Examples.SkorokhodUnitEvaluation
open scoped NNReal

namespace TauCeti.Examples.CadlagUnitExtrema

-- The supremum of `1_{{1}}` is `1`, its value at the final time, and its infimum is `0`.
example : ⨆ t, finalStep t = 1 := by
  rw [finalStep_eq_restrictUnit, iSup_restrictUnit]
  refine le_antisymm ((runningSup_le_iff _).2 fun s _ ↦ ?_) ?_
  · rw [unitStep_apply]
    split_ifs <;> norm_num
  · simpa [unitStep_apply] using self_le_runningSup (unitStep 1) 1

example : ⨅ t, finalStep t = 0 := by
  rw [finalStep_eq_restrictUnit, iInf_restrictUnit]
  refine le_antisymm ?_ ((le_pathInf_iff _ zero_le).2 fun s _ _ ↦ ?_)
  · simpa [unitStep_apply] using pathInf_le (unitStep 1) (le_refl 0) (zero_le (a := (1 : ℝ≥0)))
  · rw [unitStep_apply]
    split_ifs <;> norm_num

-- The largest jump of `1_{{1}}` is `1`: the jump at the final time counts.
example : finalStep.maxJump = 1 := by
  rw [finalStep_eq_restrictUnit, maxJump_restrictUnit, maxJump_unitStep one_pos, ite_eq_left le_rfl]

-- The restrictions of `1_{[1 + 1 / (n + 1), ∞)}` to `[0, 1]` do not tend to that of `1_{[1, ∞)}`,
-- although the paths converge on the half-line (`tendsto_unitStep`): their largest jumps do not.
example : ¬Tendsto (fun n : ℕ ↦ restrictUnit 1 (unitStep (1 + 1 / ((n : ℝ≥0) + 1)))) atTop
    (𝓝 (restrictUnit 1 (unitStep 1))) := by
  intro h
  have hpos (n : ℕ) : 0 < 1 + 1 / ((n : ℝ≥0) + 1) := by positivity
  simpa [comp_def, maxJump_unitStep, hpos] using (CadlagUnit.continuous_maxJump.tendsto _).comp h

-- The constant `2` in `CadlagUnit.dist_maxJump_le` is sharp: a path jumping from `-1` to `1` is at
-- distance `1` from the zero path.
example : ∃ f g : CadlagUnit ℝ, 0 < dist f g ∧ dist f.maxJump g.maxJump = 2 * dist f g := by
  let x : Cadlag ℝ := concat 1 (const (-1)) (const 1)
  have hx (t : ℝ≥0) : |x t| = 1 := by
    rcases lt_or_ge t 1 with h | h <;> simp [x, h]
  have hdist : dist (restrictUnit 2 x) (.const 0) = 1 := by
    refine le_antisymm (CadlagUnit.dist_le_of_forall_dist_le fun s ↦ ?_)
      (le_trans ?_ (CadlagUnit.dist_apply_zero_le _ _))
    · simp [hx]
    · simp [hx]
  have hjump : x.jumpSize 1 = 2 := by
    rw [jumpSize_concat_of_tendsto one_pos (tendsto_const_nhds.congr
      fun _ ↦ (const_apply (-1 : ℝ) _).symm)]
    norm_num [Real.dist_eq]
  refine ⟨restrictUnit 2 x, .const 0, by rw [hdist]; exact one_pos,
    le_antisymm (CadlagUnit.dist_maxJump_le _ _) ?_⟩
  rw [hdist, mul_one, CadlagUnit.maxJump_const, dist_zero_right, maxJump_restrictUnit,
    Real.norm_of_nonneg (maxJump_nonneg _ _), ← hjump]
  exact le_maxJump x one_le_two

end TauCeti.Examples.CadlagUnitExtrema
