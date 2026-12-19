/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Intensity
public import TauCeti.Probability.RandomMeasure.ShotNoise

/-!
# Marked Poisson shot noise

For a Poisson random measure of intensity `r • volume.prod ν` and a response `g` integrable
against `volume.prod ν`, the signal is integrable at each time
(`IsPoissonRandomMeasure.integrable_markedShotNoise`). Its mean is `r` times the integral
of `g` against `volume.prod ν` (`IsPoissonRandomMeasure.integral_markedShotNoise`).
When `ν` is a probability measure, `r` is the arrival rate and `ν` is the mark law.

## References

* N. Campbell, *The study of discontinuous phenomena*, Proc. Cambridge Philos. Soc. 15
  (1909), 117–136.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Proposition 2.7,
  equation (15.20) and Example 15.14.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × E)}
  {ν : Measure E} {r : ℝ≥0} {g : ℝ × E → F}

/-- A response integrable against `volume.prod ν` gives integrable Poisson shot noise at
every time, including at rate zero. -/
theorem IsPoissonRandomMeasure.integrable_markedShotNoise
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    Integrable (markedShotNoise g N t) P :=
  h.measurable.aemeasurable.integrable_markedShotNoise h.intensity_eq hg t

/-- Campbell's formula for marked Poisson shot noise with a response integrable against
`volume.prod ν`. The mean is the integral of the response against the intensity,
independent of the observation time. -/
theorem IsPoissonRandomMeasure.integral_markedShotNoise
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    ∫ ω, markedShotNoise g N t ω ∂P = r • ∫ p, g p ∂(volume.prod ν) :=
  h.measurable.aemeasurable.integral_markedShotNoise h.intensity_eq hg t

end TauCeti.Probability
