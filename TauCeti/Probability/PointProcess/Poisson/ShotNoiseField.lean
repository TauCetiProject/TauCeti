/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Mecke
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# The shot-noise field of a Poisson random measure

A random measure `Φ` on centres and weights `S × ℝ≥0` and a kernel `k : S → S → ℝ≥0∞` define the
**shot-noise field** `Z(x) = ∫ γ k(c, x) Φ(d(c, γ))`, which is the sum of `γ k(c, x)` over the
points `(c, γ)` of `Φ` when `Φ` is a sum of Dirac masses. For a Poisson random measure `Φ` with
intensity `ζ` this file computes its first and second moments, with `ρ(x) = ∫ γ k(c, x) dζ`, and
shows that it is almost surely locally integrable when `ρ` is. All moments are in `ℝ≥0∞`, so no
integrability assumption is needed.

## Main definitions

* `TauCeti.Probability.shotNoiseField Φ k x ω`: the shot-noise field `∫ γ k(c, x) (Φ ω)(d(c, γ))`.

## Main results

* `TauCeti.Probability.shotNoiseField_of_eq_sum_dirac`: for `Φ ω = ∑ᵢ δ_{(cᵢ, γᵢ)}` the field is
  `∑ᵢ γᵢ k(cᵢ, x)`.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_shotNoiseField`: the first moment
  `𝔼 Z(x) = ρ(x)`, for every intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_shotNoiseField_mul`: the second moment
  `𝔼[Z(x) Z(y)] = ρ(x) ρ(y) + ∫ γ² k(c, x) k(c, y) dζ`, for σ-finite `ζ`.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_shotNoiseField`: for σ-finite
  `ζ` and an s-finite measure `ν` on `S`, `𝔼 ∫ Z dν = ∫ ρ dν`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_lintegral_shotNoiseField_lt_top`: if `ρ` has
  finite `μ`-integral over every compact set, then almost surely `Z` has finite `μ`-integral over
  every set with compact closure.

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

variable {Ω S : Type*} [MeasurableSpace S]
  {Φ : Ω → Measure (S × ℝ≥0)} {ζ : Measure (S × ℝ≥0)} {k : S → S → ℝ≥0∞}

/-- The **shot-noise field** `Z(x) = ∫ γ k(c, x) Φ(d(c, γ))` of a random measure `Φ` on centres
and weights, with kernel `k`; it is the sum of `γ k(c, x)` over the points `(c, γ)` of `Φ`. -/
def shotNoiseField (Φ : Ω → Measure (S × ℝ≥0)) (k : S → S → ℝ≥0∞) (x : S) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂(Φ ω)

/-- The defining formula of the shot-noise field. -/
theorem shotNoiseField_def (Φ : Ω → Measure (S × ℝ≥0)) (k : S → S → ℝ≥0∞) (x : S) (ω : Ω) :
    shotNoiseField Φ k x ω = ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂(Φ ω) :=
  (rfl)

/-- The weighted kernel `(c, γ) ↦ γ k(c, x)` is measurable when `k(·, x)` is. -/
private theorem measurable_coe_snd_mul {x : S} (hk : Measurable fun c ↦ k c x) :
    Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x :=
  (measurable_coe_nnreal_ennreal.comp measurable_snd).mul (hk.comp measurable_fst)

/-- The weighted kernel `(x, (c, γ)) ↦ γ k(c, x)` is jointly measurable when `k` is. -/
private theorem measurable_uncurry_coe_snd_mul (hk : Measurable (uncurry k)) :
    Measurable (uncurry fun (x : S) (p : S × ℝ≥0) ↦ (p.2 : ℝ≥0∞) * k p.1 x) :=
  (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd)).mul
    (hk.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))

/-- The weighted integrated kernel `(c, γ) ↦ γ ∫ k(c, x) ν(dx)` is measurable. -/
private theorem measurable_coe_snd_mul_lintegral (hk : Measurable (uncurry k)) (ν : Measure S)
    [SFinite ν] : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν :=
  (measurable_coe_nnreal_ennreal.comp measurable_snd).mul
    ((hk.lintegral_prod_right' (ν := ν)).comp measurable_fst)

/-- The shot-noise field of a random measure with no points vanishes. -/
@[simp]
theorem shotNoiseField_zero (k : S → S → ℝ≥0∞) (x : S) (ω : Ω) :
    shotNoiseField (fun _ ↦ (0 : Measure (S × ℝ≥0))) k x ω = 0 :=
  lintegral_zero_measure _

/-- For `Φ ω = ∑ᵢ δ_{(cᵢ, γᵢ)}`, a sum of Dirac masses, the shot-noise field is the sum
`∑ᵢ γᵢ k(cᵢ, x)` over the points. -/
theorem shotNoiseField_of_eq_sum_dirac {ι : Type*} {x : S} {ω : Ω}
    (hk : Measurable fun c ↦ k c x) {c : ι → S} {γ : ι → ℝ≥0}
    (hΦ : Φ ω = Measure.sum fun i ↦ Measure.dirac (c i, γ i)) :
    shotNoiseField Φ k x ω = ∑' i, (γ i : ℝ≥0∞) * k (c i) x := by
  simp only [shotNoiseField_def, hΦ, lintegral_sum_measure, lintegral_dirac' _
    (measurable_coe_snd_mul hk)]

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- The shot-noise field at a point is a measurable function of the sample, for a measurable
random measure. -/
theorem measurable_shotNoiseField (hΦ : Measurable Φ) {x : S} (hk : Measurable fun c ↦ k c x) :
    Measurable (shotNoiseField Φ k x) :=
  (Measure.measurable_lintegral (measurable_coe_snd_mul hk)).comp hΦ

namespace IsPoissonRandomMeasure

/-- **First moment of the shot-noise field** of a Poisson random measure `Φ` with intensity `ζ`:
`𝔼 Z(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`, with no σ-finiteness assumption. -/
theorem lintegral_shotNoiseField (hΦ : IsPoissonRandomMeasure P Φ ζ) {x : S}
    (hk : Measurable fun c ↦ k c x) :
    ∫⁻ ω, shotNoiseField Φ k x ω ∂P = ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ :=
  hΦ.lintegral_lintegral (measurable_coe_snd_mul hk).aemeasurable

/-- **Second moment of the shot-noise field** of a Poisson random measure `Φ` with σ-finite
intensity `ζ`: `𝔼[Z(x) Z(y)] = ρ(x) ρ(y) + ∫ γ² k(c, x) k(c, y) ζ(d(c, γ))` with
`ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`. -/
theorem lintegral_shotNoiseField_mul [SigmaFinite ζ] (hΦ : IsPoissonRandomMeasure P Φ ζ)
    {x y : S} (hkx : Measurable fun c ↦ k c x) (hky : Measurable fun c ↦ k c y) :
    ∫⁻ ω, shotNoiseField Φ k x ω * shotNoiseField Φ k y ω ∂P =
      (∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ) * (∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 y ∂ζ) +
        ∫⁻ p, (p.2 : ℝ≥0∞) ^ 2 * k p.1 x * k p.1 y ∂ζ := by
  simp only [shotNoiseField_def]
  rw [hΦ.lintegral_lintegral_mul_lintegral (measurable_coe_snd_mul hkx)
    (measurable_coe_snd_mul hky)]
  congr 1
  exact lintegral_congr fun p ↦ by ring

/-- For σ-finite `ζ` and an s-finite measure `ν` on `S`, almost surely the `ν`-integral of the
shot-noise field is `∫ γ (∫ k(c, x) ν(dx)) Φ(d(c, γ))`. -/
private theorem ae_lintegral_shotNoiseField_eq [SigmaFinite ζ]
    (hΦ : IsPoissonRandomMeasure P Φ ζ) (hk : Measurable (uncurry k)) (ν : Measure S)
    [SFinite ν] :
    ∀ᵐ ω ∂P, ∫⁻ x, shotNoiseField Φ k x ω ∂ν =
      ∫⁻ p, (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν ∂Φ ω := by
  filter_upwards [hΦ.ae_sigmaFinite] with ω hω
  simp only [shotNoiseField_def]
  rw [lintegral_lintegral_swap (measurable_uncurry_coe_snd_mul hk).aemeasurable]
  exact lintegral_congr fun p ↦ lintegral_const_mul _ (hk.comp measurable_prodMk_left)

/-- **Integrated first moment of the shot-noise field**: for a Poisson random measure `Φ` with
σ-finite intensity `ζ` and an s-finite measure `ν` on `S`, `𝔼 ∫ Z dν = ∫ ρ dν` with
`ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`. -/
theorem lintegral_lintegral_shotNoiseField [SigmaFinite ζ] (hΦ : IsPoissonRandomMeasure P Φ ζ)
    (hk : Measurable (uncurry k)) (ν : Measure S) [SFinite ν] :
    ∫⁻ ω, ∫⁻ x, shotNoiseField Φ k x ω ∂ν ∂P =
      ∫⁻ x, ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂ζ ∂ν := by
  rw [lintegral_congr_ae (hΦ.ae_lintegral_shotNoiseField_eq hk ν),
    hΦ.lintegral_lintegral (measurable_coe_snd_mul_lintegral hk ν).aemeasurable,
    lintegral_lintegral_swap (measurable_uncurry_coe_snd_mul hk).aemeasurable]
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
    refine ae_lt_top' (((Measure.measurable_lintegral (measurable_coe_snd_mul_lintegral hk
      (μ.restrict (K n)))).comp hΦ.measurable).aemeasurable.congr (hae.mono fun _ h ↦ h.symm)) ?_
    rw [hΦ.lintegral_lintegral_shotNoiseField hk]
    exact (hρ _ (K.isCompact n)).ne
  filter_upwards [ae_all_iff.2 hK] with ω hω W hW
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hW
  exact (lintegral_mono_set (subset_closure.trans hn)).trans_lt (hω n)

end IsPoissonRandomMeasure

end TauCeti.Probability
