/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Mecke
public import TauCeti.Probability.RandomMeasure.ShotNoise.Field
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# The shot-noise field of a Poisson random measure

For a Poisson random measure `Φ` on centres and weights `S × ℝ≥0` with intensity `ζ` and a kernel
`k : S → S → ℝ≥0∞`, this file computes the first and second moments of the shot-noise field
`Z(x) = ∫ γ k(c, x) Φ(d(c, γ))` (`TauCeti.Probability.shotNoiseField`), with
`ρ(x) = ∫ γ k(c, x) dζ`, and shows that it is almost surely locally integrable when `ρ` is, for
σ-finite `ζ`. All moments are in `ℝ≥0∞`, so no integrability assumption is needed.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_shotNoiseField`: the first moment
  `𝔼 Z(x) = ρ(x)`, for every intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_shotNoiseField_mul`: the second moment
  `𝔼[Z(x) Z(y)] = ρ(x) ρ(y) + ∫ γ² k(c, x) k(c, y) dζ`, for σ-finite `ζ`.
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
  simp only [shotNoiseField_def]
  exact hΦ.lintegral_lintegral
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x).aemeasurable

/-- **Second moment of the shot-noise field** of a Poisson random measure `Φ` with σ-finite
intensity `ζ`: `𝔼[Z(x) Z(y)] = ρ(x) ρ(y) + ∫ γ² k(c, x) k(c, y) ζ(d(c, γ))` with
`ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`. -/
theorem lintegral_shotNoiseField_mul [SigmaFinite ζ] (hΦ : IsPoissonRandomMeasure P Φ ζ)
    {x y : S} (hkx : Measurable fun c ↦ k c x) (hky : Measurable fun c ↦ k c y) :
    ∫⁻ ω, shotNoiseField Φ k x ω * shotNoiseField Φ k y ω ∂P =
      (∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ) * (∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 y ∂ζ) +
        ∫⁻ p, (p.2 : ℝ≥0∞) ^ 2 * k p.1 x * k p.1 y ∂ζ := by
  simp only [shotNoiseField_def]
  rw [hΦ.lintegral_lintegral_mul_lintegral
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x)
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 y)]
  congr 1
  exact lintegral_congr fun p ↦ by ring

/-- For a Poisson random measure `Φ` with σ-finite intensity `ζ` and an s-finite measure `ν` on
`S`, almost surely the `ν`-integral of the shot-noise field is `∫ γ (∫ k(c, x) ν(dx)) Φ(d(c, γ))`.
-/
theorem ae_lintegral_shotNoiseField_eq [SigmaFinite ζ] (hΦ : IsPoissonRandomMeasure P Φ ζ)
    (hk : Measurable (uncurry k)) (ν : Measure S) [SFinite ν] :
    ∀ᵐ ω ∂P, ∫⁻ x, shotNoiseField Φ k x ω ∂ν =
      ∫⁻ p, (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν ∂Φ ω := by
  filter_upwards [hΦ.ae_sigmaFinite] with ω hω
  exact lintegral_shotNoiseField_eq hk ν

/-- **Integrated first moment of the shot-noise field**: for a Poisson random measure `Φ` with
σ-finite intensity `ζ` and an s-finite measure `ν` on `S`, `𝔼 ∫ Z dν = ∫ ρ dν` with
`ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`. -/
theorem lintegral_lintegral_shotNoiseField [SigmaFinite ζ] (hΦ : IsPoissonRandomMeasure P Φ ζ)
    (hk : Measurable (uncurry k)) (ν : Measure S) [SFinite ν] :
    ∫⁻ ω, ∫⁻ x, shotNoiseField Φ k x ω ∂ν ∂P =
      ∫⁻ x, ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ ∂ν := by
  rw [lintegral_congr_ae (hΦ.ae_lintegral_shotNoiseField_eq hk ν),
    hΦ.lintegral_lintegral (by fun_prop :
      Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν).aemeasurable,
    lintegral_lintegral_swap (by fun_prop :
      Measurable (uncurry fun (x : S) (p : S × ℝ≥0) ↦ (p.2 : ℝ≥0∞) * k p.1 x)).aemeasurable]
  exact lintegral_congr fun p ↦ (lintegral_const_mul _ (hk.comp measurable_prodMk_left)).symm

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
  let K := CompactExhaustion.choice S
  -- On each compact set of the exhaustion the integral has finite mean.
  have hK (n : ℕ) : ∀ᵐ ω ∂P, ∫⁻ x in K n, shotNoiseField Φ k x ω ∂μ < ∞ := by
    have hae := hΦ.ae_lintegral_shotNoiseField_eq hk (μ.restrict (K n))
    refine ae_lt_top' (((Measure.measurable_lintegral (by fun_prop : Measurable fun p : S × ℝ≥0 ↦
      (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂μ.restrict (K n))).comp hΦ.measurable).aemeasurable.congr
      (hae.mono fun _ h ↦ h.symm)) ?_
    rw [hΦ.lintegral_lintegral_shotNoiseField hk]
    exact (hρ _ (K.isCompact n)).ne
  filter_upwards [ae_all_iff.2 hK] with ω hω W hW
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hW
  exact (lintegral_mono_set (subset_closure.trans hn)).trans_lt (hω n)

end IsPoissonRandomMeasure

end TauCeti.Probability
