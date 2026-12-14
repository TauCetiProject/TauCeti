/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Transport of `Lᵖ` norms between Euclidean and coordinate spaces

`TauCeti.lpNorm_comp_toLp` identifies the real `Lᵖ` norm of a function on Euclidean space
with the norm of its pullback to the coordinate space `d → ℝ`, both with respect to volume.
It allows norm calculations to pass between the Euclidean and product models without
measurability assumptions on the function, for every exponent including zero and infinity.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Pulling a function on Euclidean space back to its coordinate space along `WithLp.toLp 2`
preserves its real `Lᵖ` norm with respect to volume, for every exponent. No measurability
assumption on the function is needed. -/
theorem lpNorm_comp_toLp {d Y : Type*} [Fintype d] [NormedAddCommGroup Y]
    (u : EuclideanSpace ℝ d → Y) (p : ℝ≥0∞) :
    lpNorm (u ∘ WithLp.toLp 2) p volume = lpNorm u p volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  simpa only [MeasurableEquiv.coe_toLp, (PiLp.volume_preserving_toLp d).map_eq] using
    ((MeasurableEquiv.toLp 2 (d → ℝ)).measurableEmbedding.eLpNorm_map_measure
      (g := u) (μ := volume) (p := p)).symm

end TauCeti
