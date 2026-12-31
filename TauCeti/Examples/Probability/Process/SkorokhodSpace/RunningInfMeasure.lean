/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.Reflected
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.SkorokhodSpace.RunningInfMeasure
import TauCeti.Examples.Probability.Process.SkorokhodSpace.Extrema

/-!
# Examples: the Stieltjes measure of minus the running infimum

* For the descending path `t ↦ -t`, which equals its running infimum at every time, the measure
  `TauCeti.Cadlag.runningInfMeasure` is Lebesgue measure on `ℝ≥0`.
* For the path `-1_{[1, ∞)}`, whose running infimum jumps at time `1`, it is the unit mass at `1`.
  So without a condition on the negative jumps of the path, the measure can have atoms.
-/

public section

open MeasureTheory Set TauCeti.Cadlag
open TauCeti.Examples.SkorokhodFiniteDimensional
open scoped ENNReal NNReal

namespace TauCeti.Examples.CadlagReflected

/-- For the path `t ↦ -t`, the measure `d(-I)` is Lebesgue measure on `ℝ≥0`. -/
example : runningInfMeasure descendingPath = nnvolume := by
  refine (eq_runningInfMeasure_of_measure_Ioc (fun s t _ ↦ ?_) (measure_singleton 0)).symm
  rw [nnvolume_Ioc, runningInf_descendingPath_apply, runningInf_descendingPath_apply, neg_sub_neg,
    ENNReal.ofReal, NNReal.sub_def]

/-- For the path `-1_{[1, ∞)}`, the measure `d(-I)` is the unit mass at time `1`. -/
example : runningInfMeasure (negPath (unitStep 1)) = Measure.dirac 1 := by
  have hfun : (fun t ↦ -runningInf (negPath (unitStep 1)) t) =
      (Ici 1).indicator fun _ ↦ (1 : ℝ) := by
    ext t
    simp [runningInf_negPath, CadlagExtrema.runningSup_unitStep, unitStep_apply, indicator_apply]
  rw [runningInfMeasure_def, hfun,
    stieltjesMeasureOfMono_indicator_Ici (fun h ↦ (h 0).not_gt one_pos) zero_le_one]
  simp

end TauCeti.Examples.CadlagReflected
