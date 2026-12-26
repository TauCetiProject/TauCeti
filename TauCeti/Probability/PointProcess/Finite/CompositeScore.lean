/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Intensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The first-order composite score of a point process

Let `X` be a random finite configuration with intensity `ρ · μ` on a window `W`, and let `ψ` take
values in a real normed space and be integrable against that intensity. The first-order composite
score `∑_{u ∈ X} ψ(u) - ∫_W ψ ρ dμ` then has mean zero
(`TauCeti.HasIntensity.integral_compositeScore_eq_zero`).
For a parametric family of intensities `ρ_θ` and `ψ = ∇_θ log ρ_θ`, this is the unbiasedness of the
estimating equation obtained from the Poisson likelihood, for any point process with intensity
`ρ_θ · μ`, Poisson or not.

## Main results

* `TauCeti.HasIntensity.integral_compositeScore_eq_zero`: the composite score has mean zero.

## References

* J. Møller and R. P. Waagepetersen, Modern statistics for spatial point processes, *Scand. J.
  Statist.* 34 (2007), 643–684, formula (47).
-/

public section

open MeasureTheory
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti.HasIntensity

variable {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableEq S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {X : Ω → Finset S} {μ : Measure S}
  {W : Set S} {ρ : S → ℝ≥0∞} {ψ : S → E}

/-- **The first-order composite score has mean zero.** If the random finite configuration `X` has
intensity `ρ · μ` on `W` and `∫_W ‖ψ‖ ρ dμ < ∞`, then `∑_{u ∈ X} ψ(u)` is integrable and
`𝔼[∑_{u ∈ X} ψ(u) - ∫_W ψ ρ dμ] = 0`. -/
theorem integral_compositeScore_eq_zero [IsProbabilityMeasure P] (hX : HasIntensity P X μ W ρ)
    (hψ : AEStronglyMeasurable ψ ((μ.restrict W).withDensity ρ))
    (hint : ∫⁻ u in W, ‖ψ u‖ₑ * ρ u ∂μ ≠ ∞) :
    Integrable (fun ω ↦ ∑ u ∈ X ω, ψ u) P ∧
      ∫ ω, (∑ u ∈ X ω, ψ u - ∫ u in W, (ρ u).toReal • ψ u ∂μ) ∂P = 0 := by
  have hρ := hX.measurable_density
  have hψi : Integrable ψ ((μ.restrict W).withDensity ρ) := by
    refine ⟨hψ, hasFiniteIntegral_iff_eNorm.2 ?_⟩
    rw [lintegral_withDensity_eq_lintegral_mul₀' hρ.aemeasurable hψ.eNorm]
    simpa only [Pi.mul_apply, mul_comm (ρ _)] using hint.lt_top
  have hsum := hX.integrable_sum hψi
  refine ⟨hsum, ?_⟩
  rw [integral_sub hsum (integrable_const _), hX.integral_sum hψi,
    hψi.integral_withDensity_eq_integral_toReal_smul hρ.aemeasurable]
  by_cases hE : CompleteSpace E
  · simp
  · simp [integral_of_not_completeSpace hE]

end TauCeti.HasIntensity
