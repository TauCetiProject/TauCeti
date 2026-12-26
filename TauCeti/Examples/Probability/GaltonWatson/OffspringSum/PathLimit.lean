/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.GaltonWatson.OffspringSum.PathLimit

/-!
# Examples: conditioned offspring numbers and the Brownian bridge

The results of `TauCeti.Probability.GaltonWatson.OffspringSum.PathLimit` in the case where the limit
is a Brownian bridge.

* For an offspring law of variance `σ²` and the scale `σ √n`, convergence before every time `a < 1`
  implies convergence on `[0, 1]`.
* The law `½ δ₀ + ½ δ₂` has span `2`: conditioning `n` numbers on adding up to `n - 1` makes sense
  for odd `n` only. The result applies along the odd integers.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction ENNReal Topology

namespace TauCeti.Examples.OffspringPathLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : Ω → C(I, ℝ)}

/-- If the Łukasiewicz path of `n` offspring numbers conditioned on adding up to `n - 1`, divided by
`σ √n`, converges to a Brownian bridge before every time `a < 1`, it does so on `[0, 1]`. -/
example (hb : IsBrownianBridge b P) (ν : Measure ℕ)
    (h : ∀ a < 1, ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F (stopAt a (interpolate n fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n)))
          ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ j, x j + 1 = n}]) atTop
      (𝓝 (∫ ω, F (stopAt a (b ω)) ∂P))) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, F (interpolate n fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n))
          ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ j, x j + 1 = n}]) atTop
      (𝓝 (∫ ω, F (b ω) ∂P)) :=
  have := hb.isProbabilityMeasure
  ν.tendsto_integral_interpolate_lukasiewiczPath_cond_of_forall_stopAt h F

/-- The conditioned words of the offspring law `½ δ₀ + ½ δ₂`, along the odd lengths `2 n + 1`. This
law has variance `1`, so the scale is the square root of the length. -/
example (hb : IsBrownianBridge b P)
    (h : ∀ a < 1, ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F (stopAt a (interpolate (2 * n + 1)
        fun k ↦ ((List.ofFn x).lukasiewiczPath k : ℝ) / √(2 * n + 1)))
          ∂(Measure.pi fun _ : Fin (2 * n + 1) ↦
            (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)[|
              {x | ∑ j, x j + 1 = 2 * n + 1}]) atTop
      (𝓝 (∫ ω, F (stopAt a (b ω)) ∂P))) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, F (interpolate (2 * n + 1)
        fun k ↦ ((List.ofFn x).lukasiewiczPath k : ℝ) / √(2 * n + 1))
          ∂(Measure.pi fun _ : Fin (2 * n + 1) ↦
            (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)[|
              {x | ∑ j, x j + 1 = 2 * n + 1}]) atTop
      (𝓝 (∫ ω, F (b ω) ∂P)) :=
  have := hb.isProbabilityMeasure
  Measure.tendsto_integral_interpolate_lukasiewiczPath_cond_of_forall_stopAt _ h F

end TauCeti.Examples.OffspringPathLimit
