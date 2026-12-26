/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Coordinate-mask integrability under the standard Gaussian measure

Under the standard Gaussian measure on `EuclideanSpace ℝ ι`, a measurable coordinatewise mask
`PiLp.coordIndicator s` belongs to every finite `Lᵖ` space, as does its composition with any
bounded linear map `U : EuclideanSpace ℝ ι →L[ℝ] Y`.

## Main declarations

* `TauCeti.Probability.memLp_coordIndicator`: finite `Lᵖ` membership of coordinate masks under
  `stdGaussian`.
* `ContinuousLinearMap.memLp_comp_coordIndicator`: finite `Lᵖ` membership of bounded linear
  images of coordinate masks under `stdGaussian`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- Under the standard Gaussian measure on `EuclideanSpace ℝ ι`, a measurable coordinate mask
`PiLp.coordIndicator s` belongs to every finite `Lᵖ` space. -/
theorem memLp_coordIndicator {s : Set ℝ} (hs : MeasurableSet s) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (PiLp.coordIndicator s : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) p
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ι)) p hp).of_le
    (PiLp.measurable_coordIndicator hs).aestronglyMeasurable
    (Filter.Eventually.of_forall (PiLp.norm_coordIndicator_le s))

end TauCeti.Probability

namespace ContinuousLinearMap

variable {ι : Type*} [Fintype ι]

/-- Composing a bounded linear map `U` on real Euclidean space with a measurable coordinate mask
belongs to every finite `Lᵖ` space under the standard Gaussian measure. -/
theorem memLp_comp_coordIndicator {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : EuclideanSpace ℝ ι →L[ℝ] Y) {s : Set ℝ} (hs : MeasurableSet s)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun g : EuclideanSpace ℝ ι ↦ U (PiLp.coordIndicator s g)) p
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  U.comp_memLp' (TauCeti.Probability.memLp_coordIndicator hs hp)

end ContinuousLinearMap
