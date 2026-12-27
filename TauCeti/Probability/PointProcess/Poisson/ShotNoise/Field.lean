/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Covariance
public import TauCeti.Probability.RandomMeasure.ShotNoise.Field
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# The shot-noise field of a Poisson random measure

For a Poisson random measure `Φ` on centres and weights `S × ℝ≥0` with intensity `ζ` and a kernel
`k : S → S → ℝ≥0∞`, this file computes the first and second moments of the shot-noise field
`Z(x) = ∫ γ k(c, x) Φ(d(c, γ))` (`TauCeti.Probability.shotNoiseField`), with
`ρ(x) = ∫ γ k(c, x) dζ`, and shows that it is almost surely locally integrable when `ρ` is, for
σ-finite `ζ`. All moments are in `ℝ≥0∞`, so no integrability assumption is needed. Only the second
moment uses the Poisson property; the other results specialize those for a general random measure in
`TauCeti.Probability.RandomMeasure.ShotNoise.Field`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_shotNoiseField`: the first moment
  `𝔼 Z(x) = ρ(x)`, for every intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_shotNoiseField_mul`: the second moment
  `𝔼[Z(x) Z(y)] = ρ(x) ρ(y) + ∫ γ² k(c, x) k(c, y) dζ`, for every intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_lintegral_shotNoiseField_eq`: for σ-finite `ζ`
  and an s-finite measure `ν` on `S`, almost surely `∫ Z dν = ∫ γ (∫ k(c, x) ν(dx)) dΦ`.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_shotNoiseField`: for σ-finite
  `ζ` and an s-finite measure `ν` on `S`, `𝔼 ∫ Z dν = ∫ ρ dν`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_lintegral_shotNoiseField_lt_top`: for σ-finite
  `ζ`, if `ρ` has finite `μ`-integral over every compact set, then almost surely `Z` has finite
  `μ`-integral over every set with compact closure.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Definition 5.2, (5.11), (5.12), Remark 5.1 and the proof
  of Proposition 5.1.
-/

public section

noncomputable section

open MeasureTheory Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
  {Φ : Ω → Measure (S × ℝ≥0)} {ζ : Measure (S × ℝ≥0)} {k : S → S → ℝ≥0∞}

namespace IsPoissonRandomMeasure

/-- **First moment of the shot-noise field** of a Poisson random measure `Φ` with intensity `ζ`:
`𝔼 Z(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`, with no σ-finiteness assumption. -/
theorem lintegral_shotNoiseField (hΦ : IsPoissonRandomMeasure P Φ ζ) {x : S}
    (hk : Measurable fun c ↦ k c x) :
    ∫⁻ ω, shotNoiseField Φ k x ω ∂P = ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ := by
  rw [Probability.lintegral_shotNoiseField hΦ.measurable.aemeasurable hk, hΦ.intensity_eq]

/-- **Second moment of the shot-noise field** of a Poisson random measure `Φ` with intensity
`ζ`: `𝔼[Z(x) Z(y)] = ρ(x) ρ(y) + ∫ γ² k(c, x) k(c, y) ζ(d(c, γ))` with
`ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`, with no σ-finiteness assumption. -/
theorem lintegral_shotNoiseField_mul (hΦ : IsPoissonRandomMeasure P Φ ζ)
    {x y : S} (hkx : Measurable fun c ↦ k c x) (hky : Measurable fun c ↦ k c y) :
    ∫⁻ ω, shotNoiseField Φ k x ω * shotNoiseField Φ k y ω ∂P =
      (∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ) * (∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 y ∂ζ) +
        ∫⁻ p, (p.2 : ℝ≥0∞) ^ 2 * k p.1 x * k p.1 y ∂ζ := by
  simp only [shotNoiseField_def]
  rw [hΦ.lintegral_lintegral_mul_lintegral
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x).aemeasurable
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 y).aemeasurable, add_comm]
  congr 1
  exact lintegral_congr fun p ↦ by ring

/-- For a Poisson random measure `Φ` with σ-finite intensity `ζ` and an s-finite measure `ν` on
`S`, almost surely the `ν`-integral of the shot-noise field is `∫ γ (∫ k(c, x) ν(dx)) Φ(d(c, γ))`.
-/
theorem ae_lintegral_shotNoiseField_eq [SigmaFinite ζ] (hΦ : IsPoissonRandomMeasure P Φ ζ)
    (hk : Measurable (uncurry k)) (ν : Measure S) [SFinite ν] :
    ∀ᵐ ω ∂P, ∫⁻ x, shotNoiseField Φ k x ω ∂ν =
      ∫⁻ p, (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν ∂Φ ω := by
  have : SigmaFinite (Measure.intensity P Φ) := by rwa [hΦ.intensity_eq]
  exact Probability.ae_lintegral_shotNoiseField_eq hΦ.measurable.aemeasurable hk ν

/-- **Integrated first moment of the shot-noise field**: for a Poisson random measure `Φ` with
σ-finite intensity `ζ` and an s-finite measure `ν` on `S`, `𝔼 ∫ Z dν = ∫ ρ dν` with
`ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`. -/
theorem lintegral_lintegral_shotNoiseField [SigmaFinite ζ] (hΦ : IsPoissonRandomMeasure P Φ ζ)
    (hk : Measurable (uncurry k)) (ν : Measure S) [SFinite ν] :
    ∫⁻ ω, ∫⁻ x, shotNoiseField Φ k x ω ∂ν ∂P =
      ∫⁻ x, ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ ∂ν := by
  have : SigmaFinite (Measure.intensity P Φ) := by rwa [hΦ.intensity_eq]
  rw [Probability.lintegral_lintegral_shotNoiseField hΦ.measurable.aemeasurable hk ν,
    hΦ.intensity_eq]

/-- **Local integrability of the shot-noise field**: let `Φ` be a Poisson random measure with
σ-finite intensity `ζ` on a weakly locally compact, σ-compact space of centres, and `μ` an
s-finite measure. If `ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))` has finite `μ`-integral over every compact
set, then almost surely the shot-noise field has finite `μ`-integral over every set with compact
closure. -/
theorem ae_lintegral_shotNoiseField_lt_top [TopologicalSpace S] [WeaklyLocallyCompactSpace S]
    [SigmaCompactSpace S] [SigmaFinite ζ] (hΦ : IsPoissonRandomMeasure P Φ ζ)
    (hk : Measurable (uncurry k)) {μ : Measure S} [SFinite μ]
    (hρ : ∀ K : Set S, IsCompact K → ∫⁻ x in K, ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ ∂μ < ∞) :
    ∀ᵐ ω ∂P, ∀ W : Set S, IsCompact (closure W) → ∫⁻ x in W, shotNoiseField Φ k x ω ∂μ < ∞ := by
  have : SigmaFinite (Measure.intensity P Φ) := by rwa [hΦ.intensity_eq]
  exact Probability.ae_lintegral_shotNoiseField_lt_top hΦ.measurable.aemeasurable hk
    (by simpa only [hΦ.intensity_eq] using hρ)

end IsPoissonRandomMeasure

end TauCeti.Probability
