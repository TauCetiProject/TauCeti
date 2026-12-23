/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomWalk.Killed

/-!
# Examples: survival of the fair sign walk from zero

Started at `0` with fair signs (`TauCeti.Probability.rademacherMeasure`), both the closed and the
strict test survive the first step with probability `1 / 2`. After two steps the closed test
still survives with probability `1 / 2`, since from `1` no step leaves `[0, ∞)`, while the strict
test survives with probability `1 / 4`. Both values follow from the first-step decomposition
`MeasureTheory.Measure.killedWalk_succ_apply`.
-/

public section

open MeasureTheory Set TauCeti.Probability TauCeti.Probability.RandomWalk

namespace TauCeti.Examples.RandomWalk.Killed

/-- The first-step decomposition of the total killed mass for fair signs. -/
theorem killedWalk_rademacherMeasure_univ (strict : Bool) (x : ℝ) (n : ℕ) :
    rademacherMeasure.killedWalk strict x (n + 1) univ =
      2⁻¹ * (allowed strict).indicator
          (fun y ↦ rademacherMeasure.killedWalk strict y n univ) (x + -1) +
        2⁻¹ * (allowed strict).indicator
          (fun y ↦ rademacherMeasure.killedWalk strict y n univ) (x + 1) := by
  rw [Measure.killedWalk_succ_apply strict x n MeasurableSet.univ, rademacherMeasure_eq,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]
  norm_num [ENNReal.smul_def]

/-- From zero with fair signs, both tests survive the first step with probability `1 / 2`. -/
example (strict : Bool) : rademacherMeasure.survivalProb strict 0 1 = 1 / 2 := by
  rw [Measure.survivalProb_eq_measureReal_killedWalk, measureReal_def,
    killedWalk_rademacherMeasure_univ]
  cases strict <;> norm_num [measure_univ]

/-- From zero with fair signs, the closed test survives two steps with probability `1 / 2`, while
the strict test does so with probability `1 / 4`. -/
example :
    rademacherMeasure.survivalProb false 0 2 = 1 / 2 ∧
      rademacherMeasure.survivalProb true 0 2 = 1 / 4 := by
  simp only [Measure.survivalProb_eq_measureReal_killedWalk, measureReal_def,
    killedWalk_rademacherMeasure_univ]
  norm_num [indicator, measure_univ, ENNReal.inv_two_add_inv_two]

end TauCeti.Examples.RandomWalk.Killed
