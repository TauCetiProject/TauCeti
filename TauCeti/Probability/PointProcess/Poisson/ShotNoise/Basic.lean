/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Intensity
public import TauCeti.Probability.RandomMeasure.ShotNoise.Basic
public import TauCeti.Probability.RandomField.Stationary

import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Marked Poisson shot noise

For a Poisson random measure of intensity `r • volume.prod ν` and a response `g` integrable
against `volume.prod ν`, the signal is integrable at each time
(`IsPoissonRandomMeasure.integrable_markedShotNoise`). Its mean is `r` times the integral
of `g` against `volume.prod ν` (`IsPoissonRandomMeasure.integral_markedShotNoise`).
When `ν` is a probability measure, `r` is the arrival rate and `ν` is the mark law.

For the same intensity and a strongly measurable response in a real normed space with its
Borel σ-algebra, the path map is measurable and its law is invariant under time shifts
(`IsPoissonRandomMeasure.map_markedShotNoise_shift`). For a measurable real-valued response,
this gives strict stationarity in the sense of
`TauCeti.IsStrictlyStationary` (`IsPoissonRandomMeasure.isStrictlyStationary_markedShotNoise`).
No integrability assumption is needed. The Bochner integral is zero by convention
whenever the integrand is not integrable against the realization.

## References

* N. Campbell, *The study of discontinuous phenomena*, Proc. Cambridge Philos. Soc. 15
  (1909), 117–136.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Proposition 2.7,
  equation (15.20), Example 15.14 and Exercise 15.10 (stationarity of finite-dimensional laws).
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

/-- For Poisson intensity `r • volume.prod ν` and a strongly measurable response in a real
normed space with its Borel σ-algebra, the path map is measurable for the product σ-algebra
and every time shift preserves its law. -/
theorem IsPoissonRandomMeasure.map_markedShotNoise_shift [MeasurableSpace F] [BorelSpace F]
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : StronglyMeasurable g) (s : ℝ) :
    Measurable (fun ω t ↦ markedShotNoise g N t ω) ∧
      P.map (fun ω t ↦ markedShotNoise g N (t + s) ω) =
        P.map (fun ω t ↦ markedShotNoise g N t ω) := by
  refine ⟨h.measurable.markedShotNoise_path hg, ?_⟩
  have hT :=
    ((measurePreserving_sub_right volume s).prodMap_of_sfinite_imp (.id ν) id).smul_measure r
  have hN := h.map hT.measurable
  rw [hT.map_eq] at hN
  simp only [← markedShotNoise_map_sub_right g N s]
  simpa only [Function.comp_def, markedShotNoise_def, id_eq] using
    ((hN.identDistrib h).comp (measurable_id.markedShotNoise_path hg)).map_eq

/-- For Poisson intensity `r • volume.prod ν` and a measurable real response, every
finite-dimensional law of the shot noise is invariant under time shifts. -/
theorem IsPoissonRandomMeasure.isStrictlyStationary_markedShotNoise
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν)) {g : ℝ × E → ℝ}
    (hg : Measurable g) : IsStrictlyStationary (markedShotNoise g N) P := by
  let := h.isProbabilityMeasure
  have hm := h.measurable.markedShotNoise_path hg.stronglyMeasurable
  exact (isStrictlyStationary_iff_map_add hm.aemeasurable).mpr fun s ↦
    (h.map_markedShotNoise_shift hg.stronglyMeasurable s).2

end TauCeti.Probability
