/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Ergodic
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.CharacteristicFunction
import TauCeti.Examples.Combinatorics.Tiling.Lozenge.SineWeights

/-!
# Checks for the ergodic Gibbs measures of every slope

At the slope `(1/3, 1/3)` the sine weights are `√3/2` times the uniform weights, and they have the
same determinantal measure as the uniform weights.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.LozengeSlopeErgodic

/-- The determinantal measure of the sine weights of `(1/3, 1/3)` is that of the uniform
weights. -/
theorem lozengeLiquidMeasure_lozengeSineWeights_third_third
    (h : IsLiquidWeights (lozengeSineWeights (1 / 3) (1 / 3) 0)
      (lozengeSineWeights (1 / 3) (1 / 3) 1) (lozengeSineWeights (1 / 3) (1 / 3) 2)) :
    lozengeLiquidMeasure (lozengeSineWeights (1 / 3) (1 / 3)) h =
      lozengeLiquidMeasure (fun _ => 1) LozengeCharFun.isLiquidWeights_one_one_one := by
  refine Eq.trans ?_ (lozengeLiquidMeasure_const_mul (w := fun _ => 1)
    LozengeCharFun.isLiquidWeights_one_one_one (c := √3 / 2) (by positivity))
  congr 1
  rw [LozengeSineWeights.lozengeSineWeights_third_third]
  simp only [mul_one]

end TauCeti.Examples.LozengeSlopeErgodic
