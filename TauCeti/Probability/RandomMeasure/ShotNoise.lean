/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMeasure.Intensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Marked shot noise

At time `t`, `markedShotNoise` integrates `(s, m) ↦ g (t - s, m)` against a random measure
on time and marks. A zero response kernel or a zero driving measure gives the zero signal.

Suppose `N` is almost everywhere measurable with intensity `r • volume.prod ν` and `g` is
integrable against `volume.prod ν`. The signal is integrable at each time
(`AEMeasurable.integrable_markedShotNoise`). Its integral against the sample measure is
`r` times the integral of `g` against `volume.prod ν` (`AEMeasurable.integral_markedShotNoise`).
This is independent of time because `(s, m) ↦ (t - s, m)` preserves the product measure.

The responses may take values in any real normed space. Mathlib takes the Bochner integral
to be zero for an incomplete target space and `volume.prod ν` to be zero when `ν` is not
s-finite.

## References

* N. Campbell, *The study of discontinuous phenomena*, Proc. Cambridge Philos. Soc. 15
  (1909), 117–136.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Proposition 2.7,
  equation (15.20) and Example 15.14.
* For a general Poisson field with measurable kernel slices, see `integrable_shotNoise` and
  `integral_shotNoise` in `PaperLib/Probability/StochasticGeometry/MarkedThinning.lean`
  of `google-deepmind/formal-papers`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The marked shot noise with response kernel `g` driven by the random measure `N`,
evaluated at time `t`. The integral is the Bochner integral against each realization of `N`. -/
noncomputable def markedShotNoise (g : ℝ × E → F) (N : Ω → Measure (ℝ × E)) (t : ℝ) : Ω → F :=
  fun ω ↦ ∫ p, g (t - p.1, p.2) ∂N ω

/-- The value at time `t` integrates the response at the elapsed time and mark. -/
theorem markedShotNoise_def (g : ℝ × E → F) (N : Ω → Measure (ℝ × E)) (t : ℝ) :
    markedShotNoise g N t = fun ω ↦ ∫ p, g (t - p.1, p.2) ∂N ω :=
  (rfl)

/-- A zero response kernel gives the zero signal for every driving measure. -/
@[simp] theorem markedShotNoise_zero_kernel (N : Ω → Measure (ℝ × E)) :
    markedShotNoise (0 : ℝ × E → F) N = 0 := by
  funext t ω
  simp [markedShotNoise_def]

/-- A zero driving measure gives the zero signal for every response kernel. -/
@[simp] theorem markedShotNoise_zero_measure (g : ℝ × E → F) :
    markedShotNoise g (0 : Ω → Measure (ℝ × E)) = 0 := by
  funext t ω
  simp [markedShotNoise_def]

variable [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × E)}
  {ν : Measure E} {r : ℝ≥0} {g : ℝ × E → F}

private theorem integrable_and_integral_markedShotNoise
    (hN : AEMeasurable N P) (hΛ : Measure.intensity P N = r • volume.prod ν)
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    Integrable (markedShotNoise g N t) P ∧
      ∫ ω, markedShotNoise g N t ω ∂P = r • ∫ p, g p ∂(volume.prod ν) := by
  have hT := ((volume.measurePreserving_sub_left t).prodMap_of_sfinite_imp (.id ν) id).hasLaw
  have hf := (hT.integrable_comp hg).smul_measure_nnreal (c := r)
  have heq := hT.integral_comp hg.aestronglyMeasurable
  simp only [Function.comp_def, Prod.map_def, id_eq] at hf heq
  rw [← hΛ] at hf
  rw [markedShotNoise_def]
  refine ⟨Measure.integrable_integral_intensity hN hf, ?_⟩
  rw [← Measure.integral_intensity hN hf, hΛ, integral_smul_nnreal_measure]
  exact congrArg (r • ·) heq

/-- For an almost everywhere measurable random measure of intensity `r • volume.prod ν`,
a response integrable against `volume.prod ν` gives integrable marked shot noise at every time. -/
theorem _root_.AEMeasurable.integrable_markedShotNoise
    (hN : AEMeasurable N P) (hΛ : Measure.intensity P N = r • volume.prod ν)
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    Integrable (markedShotNoise g N t) P :=
  (integrable_and_integral_markedShotNoise hN hΛ hg t).1

/-- Campbell's formula for marked shot noise. If `N` is almost everywhere measurable with
intensity `r • volume.prod ν` and `g` is integrable against `volume.prod ν`, the integral of the
signal against `P` is independent of the observation time. -/
theorem _root_.AEMeasurable.integral_markedShotNoise
    (hN : AEMeasurable N P) (hΛ : Measure.intensity P N = r • volume.prod ν)
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    ∫ ω, markedShotNoise g N t ω ∂P = r • ∫ p, g p ∂(volume.prod ν) :=
  (integrable_and_integral_markedShotNoise hN hΛ hg t).2

end TauCeti.Probability
