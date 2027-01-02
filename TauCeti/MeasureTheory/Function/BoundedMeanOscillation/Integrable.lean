/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Integrability of functions with finite BMO seminorm

A function with finite BMO seminorm is integrable on every ball of finite measure. Local
integrability is part of the definition of `TauCeti.MemBMO`; here only a.e. strong measurability on
the ball is assumed. The counterpart for the VMO modulus is
`MeasureTheory.AEStronglyMeasurable.locallyIntegrable_of_vmoModulus_ne_top`.

## Main declarations

* `MeasureTheory.AEStronglyMeasurable.integrableOn_ball_of_bmoSeminorm_ne_top`: an a.e. strongly
  measurable function with finite BMO seminorm is integrable on every ball of finite measure.
-/

public section

namespace TauCeti

open MeasureTheory Metric
open scoped ENNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X}

/-- An a.e. strongly measurable function with finite BMO seminorm is integrable on every ball of
finite measure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrableOn_ball_of_bmoSeminorm_ne_top
    {f : X → F} {c : X} {r : ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict (ball c r))) (h : bmoSeminorm f μ ≠ ∞)
    (hμ : μ (ball c r) ≠ ∞) : IntegrableOn f (ball c r) μ := by
  by_contra hfs
  refine h (top_le_iff.1 ?_)
  rw [← setLAverage_enorm_sub_const_eq_top hf hμ hfs (⨍ z in ball c r, f z ∂μ)]
  exact setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r

end TauCeti
