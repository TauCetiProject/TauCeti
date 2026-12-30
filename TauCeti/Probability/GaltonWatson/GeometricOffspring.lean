/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.GaltonWatson.Kernel
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Geometric offspring laws

For `0 < p < 1`, take the geometric law of parameter `p`, with mass `(1 - p) ^ k * p` at `k`, as
offspring law. The Bienaymé–Galton–Watson tree conditioned on its number of vertices is then a
uniform plane tree (`TauCeti.Probability.sizeConditionedLaw_geometric_eq_uniformOn`). This file
computes the mean and the span of this offspring law. For `p = 1 / 2` it is critical. Its variance
is `TauCeti.Probability.variance_natCast_geometricMeasure`.

## Main results

* `MeasureTheory.Measure.offspringMean_geometricMeasure`: the mean is `(1 - p) / p`.
* `MeasureTheory.Measure.offspringSpan_geometricMeasure`: the span is `1` for `0 < p < 1`.
-/

public section

open ProbabilityTheory TauCeti.Probability unitInterval

namespace MeasureTheory.Measure

/-- The mean of the geometric offspring law of parameter `p` is `(1 - p) / p`. For `p = 0`, where
the law is the point mass at `0` by convention, both sides are `0`. -/
@[simp]
theorem offspringMean_geometricMeasure (p : I) :
    (geometricMeasure p).offspringMean = ENNReal.ofReal ((1 - p) / p) := by
  rw [offspringMean_def, lintegral_cast_geometricMeasure]

/-- The geometric offspring law of parameter `0 < p < 1` has span `1`, since it charges `1`. For
`p = 0` and `p = 1` it is the point mass at `0`, of span `0`. -/
@[simp]
theorem offspringSpan_geometricMeasure {p : I} (h0 : p ≠ 0) (h1 : p ≠ 1) :
    (geometricMeasure p).offspringSpan = 1 :=
  Nat.dvd_one.1 <| offspringSpan_dvd <|
    (measureReal_ne_zero_iff).1 (geometricMeasure_real_singleton_pos h0 h1 1).ne'

end MeasureTheory.Measure
