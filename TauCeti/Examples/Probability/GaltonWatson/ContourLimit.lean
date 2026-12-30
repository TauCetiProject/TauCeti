/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ContourLimit
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Examples: contours of large conditioned trees

Let `b` be a Brownian bridge and `V b` its Vervaat transform, and let `C` be the contour of the
Bienaymé–Galton–Watson tree conditioned to have `n` vertices.

* For geometric offspring of parameter `½`, the conditioned tree is uniform among the plane trees
  with `n` vertices and `σ² = 2`. Aldous's path `t ↦ C (2 n t - 1)`, multiplied by `√2 / √n`,
  converges in distribution to `2 V b`.
* For Poisson offspring of mean `1`, `σ² = 1`, and the path `t ↦ C (2 n t)`, divided by `√n`,
  converges in distribution to `2 V b`. Labelling the vertices of the conditioned tree uniformly at
  random and forgetting the order of siblings gives a uniform rooted Cayley tree.
-/

public section

open ContinuousMap Filter MeasureTheory Measure ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace TauCeti.Examples.GaltonWatsonContourLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : Ω → C(I, ℝ)}

/-- Aldous's theorem for the uniform plane tree with `n` vertices. -/
example (hb : IsBrownianBridge b P) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F ((√2 / √n) •
        interpolate (2 * n) fun k ↦ (t.contour.getD (k - 1) 0 : ℝ))
          ∂(geometricMeasure half).sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((2 : ℝ) • vervaat (b ω)) ∂P)) := by
  simpa only [GaltonWatsonLocalLimit.variance_geometricMeasure_half] using
    tendsto_integral_smul_interpolate_contour_sizeConditionedLaw_vervaat
      GaltonWatsonLocalLimit.offspringMean_geometricMeasure_half
      (by simp [GaltonWatsonLocalLimit.variance_geometricMeasure_half])
      GaltonWatsonLocalLimit.offspringSpan_geometricMeasure_half hb 1 F

/-- Poisson offspring of mean `1`, with the contour run at speed `2 n` without delay. -/
example (hb : IsBrownianBridge b P) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ • interpolate (2 * n) fun k ↦ (t.contour.getD k 0 : ℝ))
      ∂(poissonMeasure 1).sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((2 : ℝ) • vervaat (b ω)) ∂P)) := by
  have hspan : (poissonMeasure 1).offspringSpan = 1 :=
    Nat.dvd_one.1 (offspringSpan_dvd (by simp [poissonMeasure_singleton, Real.exp_pos]))
  simpa using tendsto_integral_smul_interpolate_contour_sizeConditionedLaw_vervaat
    (ν := poissonMeasure 1) (by simp) (by simp) hspan hb 0 F

end TauCeti.Examples.GaltonWatsonContourLimit
