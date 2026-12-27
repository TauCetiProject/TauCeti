/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.JointLimit
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.PoissonExtinction
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: heights and Łukasiewicz paths of large conditioned trees

Let `ν` be an offspring law of mean `1` and finite variance `σ² > 0`, and let `a < 1`. In the
Bienaymé–Galton–Watson tree of `ν` conditioned to have `n` vertices, the height of the vertex `k` is
close to `2 / σ²` times the value at `k` of the Łukasiewicz path, uniformly over `k ≤ a n`: for
every `ε > 0`, the probability that they differ by more than `ε √n` for some `k ≤ a n` tends to `0`.

* For geometric offspring of parameter `½`, for which the conditioned tree is uniform, `σ² = 2`: the
  heights are close to the Łukasiewicz path itself.
* For Poisson offspring of mean `1`, `σ² = 1`: the heights are close to twice the Łukasiewicz path.
  Labelling the vertices of the conditioned tree uniformly at random and forgetting the order of
  siblings gives a uniform rooted Cayley tree.

Let `b` be a Brownian bridge and `V b` its Vervaat transform. If moreover `ν` has span `1`, the
Łukasiewicz path divided by `σ √n`, the height function divided by `√n` and the contour function
divided by `√n` converge jointly to `(V b, (2 / σ) V b, (2 / σ) V b)`.

* For the uniform plane tree the limit is `(V b, √2 V b, √2 V b)`. So the contour function divided
  by `√(2 n)` converges to `V b`.
* For Poisson offspring of mean `1` the limit is `(V b, 2 V b, 2 V b)`.
-/

public section

open ContinuousMap Filter MeasureTheory Measure ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace TauCeti.Examples.GaltonWatsonJointLimit

/-- Geometric offspring of parameter `½`: the heights are close to the Łukasiewicz path, at the
scale `√n` and uniformly over the vertices `k ≤ a n`, for every `a < 1`. -/
example {a ε : ℝ} (ha : a < 1) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (geometricMeasure half).sizeConditionedLaw n {t | ∃ k : ℕ,
      (k : ℝ) ≤ a * n ∧ ε * √n < |(t.heights.getD k 0 : ℝ) - t.degrees.lukasiewiczPath k|})
      atTop (𝓝 0) := by
  simpa [GaltonWatsonLocalLimit.variance_geometricMeasure_half] using
    tendsto_sizeConditionedLaw_exists_lt_abs_heights_sub (ν := geometricMeasure half)
      GaltonWatsonLocalLimit.offspringMean_geometricMeasure_half
      (by simp [GaltonWatsonLocalLimit.variance_geometricMeasure_half]) ha hε

/-- Poisson offspring of mean `1`: the heights are close to twice the Łukasiewicz path, at the scale
`√n` and uniformly over the vertices `k ≤ a n`, for every `a < 1`. -/
example {a ε : ℝ} (ha : a < 1) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonMeasure 1).sizeConditionedLaw n {t | ∃ k : ℕ,
      (k : ℝ) ≤ a * n ∧ ε * √n < |(t.heights.getD k 0 : ℝ) - 2 * t.degrees.lukasiewiczPath k|})
      atTop (𝓝 0) := by
  simpa using tendsto_sizeConditionedLaw_exists_lt_abs_heights_sub (ν := poissonMeasure 1)
    (by simp) (by simp) ha hε

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : Ω → C(I, ℝ)}

/-- The uniform plane tree with `n` vertices: the Łukasiewicz path divided by `√(2 n)`, the height
function divided by `√n` and the contour function divided by `√n` converge jointly in distribution
to `(V b, √2 V b, √2 V b)`. -/
theorem tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_uniformOn
    (hb : IsBrownianBridge b P) (F : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
          (t.degrees.lukasiewiczPath k : ℝ) / √(2 * n),
        (√n)⁻¹ • t.heightFunction, (√n)⁻¹ • t.contourFunction)
          ∂uniformOn {t : PlaneTree Unit | t.size = n}) atTop
      (𝓝 (∫ ω, F (vervaat (b ω), √2 • vervaat (b ω), √2 • vervaat (b ω)) ∂P)) := by
  simpa [GaltonWatsonLocalLimit.variance_geometricMeasure_half,
    Probability.sizeConditionedLaw_geometric_eq_uniformOn] using
    tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw_vervaat
      GaltonWatsonLocalLimit.offspringMean_geometricMeasure_half
      (by simp [GaltonWatsonLocalLimit.variance_geometricMeasure_half])
      GaltonWatsonLocalLimit.offspringSpan_geometricMeasure_half hb F

/-- The contour function of the uniform plane tree with `n` vertices, divided by `√(2 n)`, converges
in distribution to `V b`. -/
example (hb : IsBrownianBridge b P) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F ((√(2 * n))⁻¹ • t.contourFunction)
        ∂uniformOn {t : PlaneTree Unit | t.size = n}) atTop
      (𝓝 (∫ ω, F (vervaat (b ω)) ∂P)) := by
  have h := tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_uniformOn hb
    (F.compContinuous ⟨fun p ↦ (√2)⁻¹ • p.2.2, by fun_prop⟩)
  simpa [smul_smul, mul_comm] using h

/-- Poisson offspring of mean `1`: the Łukasiewicz path, the height function and the contour
function, all divided by `√n`, converge jointly in distribution to `(V b, 2 V b, 2 V b)`. -/
example (hb : IsBrownianBridge b P) (F : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦ (t.degrees.lukasiewiczPath k : ℝ) / √n,
        (√n)⁻¹ • t.heightFunction, (√n)⁻¹ • t.contourFunction)
          ∂(poissonMeasure 1).sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (vervaat (b ω), (2 : ℝ) • vervaat (b ω), (2 : ℝ) • vervaat (b ω)) ∂P)) := by
  simpa using
    tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw_vervaat
      (ν := poissonMeasure 1) (by simp) (by simp)
      (Probability.offspringSpan_poissonMeasure one_ne_zero) hb F

end TauCeti.Examples.GaltonWatsonJointLimit
