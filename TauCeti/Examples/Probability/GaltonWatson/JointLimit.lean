/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.GaltonWatson.JointLimit
public import TauCeti.Topology.ContinuousMap.Vervaat
import TauCeti.Examples.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree.Limit
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Examples.Probability.GaltonWatson.VervaatLimit
import TauCeti.Probability.GaltonWatson.PoissonExtinction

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

Let `b` be a Brownian bridge and `V b` its Vervaat transform. The last examples take as a hypothesis
that the interpolated Łukasiewicz path of `n` independent offspring numbers of law `ν`, of mean `1`
and finite variance `σ² > 0` as above, conditioned on adding up to `n - 1` and divided by `σ √n`,
converges in distribution to `b`. They deduce the joint limit `(V b, (2 / σ) V b, (2 / σ) V b)` of
the Łukasiewicz path, the height function and the contour function of the conditioned tree, and the
convergence of the tree, with edges of length `1 / √n`, to the tree coded by `(2 / σ) V b`, which is
the conclusion of Aldous's theorem.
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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : Ω → C(I, ℝ)} {ν : Measure ℕ}
  [IsProbabilityMeasure ν]

/-- **Joint limit from the Łukasiewicz bridge.** Let `ν` be an offspring law of mean `1` and finite
variance `σ² > 0`. If the interpolated Łukasiewicz path of `n` independent offspring numbers of law
`ν` conditioned on adding up to `n - 1`, divided by `σ √n`, converges in distribution to a Brownian
bridge `b`, then the Łukasiewicz path divided by `σ √n`, the height function divided by `√n` and the
contour function divided by `√n` of the tree conditioned to have `n` vertices converge jointly to
`(V b, (2 / σ) V b, (2 / σ) V b)`, where `V b` is the Vervaat transform of `b`. -/
theorem tendsto_integral_sizeConditionedLaw_of_isBrownianBridge (hcrit : ν.offspringMean = 1)
    (hσ : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F (interpolate n fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n))
          ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ j, x j + 1 = n}]) atTop
      (𝓝 (∫ ω, F (b ω) ∂P))) (F : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
          (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n),
        (√n)⁻¹ • t.heightFunction, (√n)⁻¹ • t.contourFunction) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (vervaat (b ω), (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω),
        (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)) ∂P)) :=
  tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw hcrit hσ
    tendsto_id (VervaatLimit.tendsto_integral_sizeConditionedLaw_of_isBrownianBridge hσ hb h) F

/-- **The conclusion of Aldous's theorem, from the Łukasiewicz bridge.** Let `ν` be an offspring law
of mean `1` and finite variance `σ² > 0`. If the interpolated Łukasiewicz path of `n` independent
offspring numbers of law `ν` conditioned on adding up to `n - 1`, divided by `σ √n`, converges in
distribution to a Brownian bridge `b`, then the tree conditioned to have `n` vertices, with edges of
length `1 / √n`, its root and the uniform measure on its vertices, converges in distribution to the
tree coded by `(2 / σ) V b`, where `V b` is the Vervaat transform of `b`. -/
example (hcrit : ν.offspringMean = 1)
    (hσ : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F (interpolate n fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n))
          ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ j, x j + 1 = n}]) atTop
      (𝓝 (∫ ω, F (b ω) ∂P))) (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√n)⁻¹) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (codedTreeClass ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω))) ∂P)) :=
  PlaneTreeLimit.tendsto_integral_scaledTreeClass_sizeConditionedLaw hb (fun G ↦
    tendsto_integral_sizeConditionedLaw_of_isBrownianBridge hcrit hσ hb h
      (G.compContinuous ⟨fun p ↦ p.2.2, by fun_prop⟩)) F

end TauCeti.Examples.GaltonWatsonJointLimit
