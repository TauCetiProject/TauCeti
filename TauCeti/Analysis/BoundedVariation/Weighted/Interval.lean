/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.VariationMeasure
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.BoundedVariation.OneDimensional.Interval

/-!
# Weighted perimeter of an interval

The perimeter of a nonempty bounded interval on the line is the sum of the weight density at
its two endpoints. The unweighted variation measure is the sum of their Dirac masses.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.Real

variable {a b : ℝ}

/-- The weighted perimeter of a nonempty bounded open interval is the sum of its endpoint
densities. -/
theorem weightedPerimeter_Ioo {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) (hab : a < b) :
    weightedPerimeter W ⊤ (Ioo a b) =
      ENNReal.ofReal (Real.exp (-W a)) + ENNReal.ofReal (Real.exp (-W b)) := by
  rw [weightedPerimeter_def, weightedVariation_eq_lintegral_variationMeasure
    (u := (Ioo a b).indicator (1 : ℝ → ℝ)) hW
    (locallyIntegrableOn_indicator_const measurableSet_Ioo.nullMeasurableSet 1)
    (fun _ hK _ ↦ (convex_Ioo a b).exists_opens_totalVariationOn_indicator_ne_top hK.isBounded),
    variationMeasure_indicator_Ioo hab, lintegral_add_measure]
  simp

end TauCeti.Real
