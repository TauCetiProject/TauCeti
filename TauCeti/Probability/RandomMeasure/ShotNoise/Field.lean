/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.RandomMeasure.Intensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.GiryMonad

/-!
# The shot-noise field of a random measure

A random measure `Φ` on centres and weights `S × ℝ≥0` and a kernel `k : S → S → ℝ≥0∞` define the
**shot-noise field** `Z(x) = ∫ γ k(c, x) Φ(d(c, γ))`, which is the sum of `γ k(c, x)` over the
points `(c, γ)` of `Φ` when `Φ` is a sum of Dirac masses. This file gives the definition and the
facts that hold for every random measure: with the intensity `ζ` of `Φ`
(`MeasureTheory.Measure.intensity`) and `ρ(x) = ∫ γ k(c, x) dζ`, the mean of `Z(x)` is `ρ(x)`,
and `Z` is almost surely locally integrable when `ρ` is, for σ-finite `ζ`. The second moment of the
field of a Poisson random measure is in `TauCeti.Probability.PointProcess.Poisson.ShotNoise.Field`.

## Main definitions

* `TauCeti.Probability.shotNoiseField Φ k x ω`: the shot-noise field `∫ γ k(c, x) (Φ ω)(d(c, γ))`.

## Main results

* `TauCeti.Probability.shotNoiseField_of_eq_sum_dirac`: for `Φ ω = ∑ᵢ δ_{(cᵢ, γᵢ)}` the field is
  `∑ᵢ γᵢ k(cᵢ, x)`.
* `TauCeti.Probability.measurable_shotNoiseField`: the field at a point is measurable in the
  sample.
* `TauCeti.Probability.measurable_shotNoiseField_left`: for s-finite `Φ ω`, the field is
  measurable in the point.
* `TauCeti.Probability.lintegral_shotNoiseField_eq`: for s-finite `Φ ω` and `ν`,
  `∫ Z dν = ∫ γ (∫ k(c, x) ν(dx)) Φ(d(c, γ))`.
* `TauCeti.Probability.lintegral_shotNoiseField`: the first moment `𝔼 Z(x) = ρ(x)`, for every
  intensity.
* `TauCeti.Probability.ae_lintegral_shotNoiseField_eq`: for σ-finite `ζ` and s-finite `ν`, almost
  surely `∫ Z dν = ∫ γ (∫ k(c, x) ν(dx)) dΦ`.
* `TauCeti.Probability.lintegral_lintegral_shotNoiseField`: for σ-finite `ζ` and s-finite `ν`,
  `𝔼 ∫ Z dν = ∫ ρ dν`.
* `TauCeti.Probability.ae_lintegral_shotNoiseField_lt_top`: for σ-finite `ζ`, if `ρ` has finite
  `μ`-integral over every compact set, then almost surely `Z` has finite `μ`-integral over every
  set with compact closure.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Definition 5.2 and, for the first moment and local
  integrability, (5.11), Remark 5.1 and the proof of Proposition 5.1.
-/

public section

noncomputable section

open MeasureTheory Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace S] {Φ : Ω → Measure (S × ℝ≥0)} {k : S → S → ℝ≥0∞}

/-- The **shot-noise field** `Z(x) = ∫ γ k(c, x) Φ(d(c, γ))` of a random measure `Φ` on centres
and weights, with kernel `k`. When `Φ ω` is a sum of Dirac masses and `c ↦ k c x` is measurable, it
is the sum of `γ k(c, x)` over the points `(c, γ)`
(`TauCeti.Probability.shotNoiseField_of_eq_sum_dirac`). -/
def shotNoiseField (Φ : Ω → Measure (S × ℝ≥0)) (k : S → S → ℝ≥0∞) (x : S) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂(Φ ω)

/-- The defining formula of the shot-noise field. -/
theorem shotNoiseField_def (Φ : Ω → Measure (S × ℝ≥0)) (k : S → S → ℝ≥0∞) (x : S) (ω : Ω) :
    shotNoiseField Φ k x ω = ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂(Φ ω) :=
  (rfl)

/-- The shot-noise field of the zero random measure vanishes. -/
@[simp]
theorem shotNoiseField_zero_measure (k : S → S → ℝ≥0∞) :
    shotNoiseField (0 : Ω → Measure (S × ℝ≥0)) k = 0 := by
  funext x ω
  simp [shotNoiseField_def]

/-- A zero kernel gives the zero field for every driving measure. -/
@[simp]
theorem shotNoiseField_zero_kernel (Φ : Ω → Measure (S × ℝ≥0)) :
    shotNoiseField Φ (0 : S → S → ℝ≥0∞) = 0 := by
  funext x ω
  simp [shotNoiseField_def]

/-- For `Φ ω = ∑ᵢ δ_{(cᵢ, γᵢ)}`, a sum of Dirac masses, the shot-noise field is the sum
`∑ᵢ γᵢ k(cᵢ, x)` over the points. -/
theorem shotNoiseField_of_eq_sum_dirac {ι : Type*} {x : S} {ω : Ω}
    (hk : Measurable fun c ↦ k c x) {c : ι → S} {γ : ι → ℝ≥0}
    (hΦ : Φ ω = Measure.sum fun i ↦ Measure.dirac (c i, γ i)) :
    shotNoiseField Φ k x ω = ∑' i, (γ i : ℝ≥0∞) * k (c i) x := by
  simp only [shotNoiseField_def, hΦ, lintegral_sum_measure, lintegral_dirac' _
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x)]

/-- For a sample `ω` at which `Φ ω` is s-finite, the shot-noise field is a measurable function of
the point, for a jointly measurable kernel. -/
@[fun_prop]
theorem measurable_shotNoiseField_left {ω : Ω} [SFinite (Φ ω)] (hk : Measurable (uncurry k)) :
    Measurable fun x ↦ shotNoiseField Φ k x ω := by
  simp only [shotNoiseField_def]
  exact (by fun_prop : Measurable (uncurry fun (x : S) (p : S × ℝ≥0) ↦ (p.2 : ℝ≥0∞) * k p.1 x)
    ).lintegral_prod_right'

/-- For a sample `ω` at which `Φ ω` is s-finite and an s-finite measure `ν` on `S`, the
`ν`-integral of the shot-noise field is `∫ γ (∫ k(c, x) ν(dx)) Φ(d(c, γ))`. -/
theorem lintegral_shotNoiseField_eq {ω : Ω} [SFinite (Φ ω)] (hk : Measurable (uncurry k))
    (ν : Measure S) [SFinite ν] :
    ∫⁻ x, shotNoiseField Φ k x ω ∂ν = ∫⁻ p, (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν ∂Φ ω := by
  simp only [shotNoiseField_def]
  rw [lintegral_lintegral_swap (by fun_prop :
    Measurable (uncurry fun (x : S) (p : S × ℝ≥0) ↦ (p.2 : ℝ≥0∞) * k p.1 x)).aemeasurable]
  exact lintegral_congr fun p ↦ lintegral_const_mul _ (hk.comp measurable_prodMk_left)

variable [MeasurableSpace Ω]

/-- The shot-noise field at a point is a measurable function of the sample, for a measurable
random measure. -/
@[fun_prop]
theorem measurable_shotNoiseField (hΦ : Measurable Φ) {x : S} (hk : Measurable fun c ↦ k c x) :
    Measurable (shotNoiseField Φ k x) := by
  rw [funext (shotNoiseField_def Φ k x)]
  exact (Measure.measurable_lintegral
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x)).comp hΦ

variable {P : Measure Ω}

/-- **First moment of the shot-noise field** of a random measure `Φ`:
`𝔼 Z(x) = ∫ γ k(c, x) ζ(d(c, γ))` for the intensity `ζ` of `Φ`, in `ℝ≥0∞`, with no σ-finiteness
assumption. -/
theorem lintegral_shotNoiseField (hΦ : AEMeasurable Φ P) {x : S}
    (hk : Measurable fun c ↦ k c x) :
    ∫⁻ ω, shotNoiseField Φ k x ω ∂P =
      ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂Measure.intensity P Φ := by
  simp only [shotNoiseField_def]
  exact (Measure.lintegral_intensity hΦ
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x).aemeasurable).symm

/-- For a random measure `Φ` with σ-finite intensity and an s-finite measure `ν` on `S`, almost
surely the `ν`-integral of the shot-noise field is `∫ γ (∫ k(c, x) ν(dx)) Φ(d(c, γ))`. -/
theorem ae_lintegral_shotNoiseField_eq [SigmaFinite (Measure.intensity P Φ)]
    (hΦ : AEMeasurable Φ P) (hk : Measurable (uncurry k)) (ν : Measure S) [SFinite ν] :
    ∀ᵐ ω ∂P, ∫⁻ x, shotNoiseField Φ k x ω ∂ν =
      ∫⁻ p, (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν ∂Φ ω := by
  have : SigmaFinite (P.bind Φ) := by rwa [← Measure.intensity_def]
  filter_upwards [Measure.ae_sigmaFinite_of_bind hΦ] with ω hω
  exact lintegral_shotNoiseField_eq hk ν

/-- **Integrated first moment of the shot-noise field**: for a random measure `Φ` with σ-finite
intensity `ζ` and an s-finite measure `ν` on `S`, `𝔼 ∫ Z dν = ∫ ρ dν` with
`ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))`, in `ℝ≥0∞`. -/
theorem lintegral_lintegral_shotNoiseField [SigmaFinite (Measure.intensity P Φ)]
    (hΦ : AEMeasurable Φ P) (hk : Measurable (uncurry k)) (ν : Measure S) [SFinite ν] :
    ∫⁻ ω, ∫⁻ x, shotNoiseField Φ k x ω ∂ν ∂P =
      ∫⁻ x, ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂Measure.intensity P Φ ∂ν := by
  rw [lintegral_congr_ae (ae_lintegral_shotNoiseField_eq hΦ hk ν),
    ← Measure.lintegral_intensity hΦ (by fun_prop :
      Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν).aemeasurable]
  -- Apply Tonelli to the intensity viewed as a constant random measure.
  simpa only [shotNoiseField_def] using
    (lintegral_shotNoiseField_eq (Φ := fun _ : Unit ↦ Measure.intensity P Φ) (ω := ()) hk ν).symm

/-- **Local integrability of the shot-noise field**: let `Φ` be a random measure with σ-finite
intensity `ζ` on a weakly locally compact, σ-compact space of centres, and `μ` an s-finite measure.
If `ρ(x) = ∫ γ k(c, x) ζ(d(c, γ))` has finite `μ`-integral over every compact set, then almost
surely the shot-noise field has finite `μ`-integral over every set with compact closure. -/
theorem ae_lintegral_shotNoiseField_lt_top [TopologicalSpace S] [WeaklyLocallyCompactSpace S]
    [SigmaCompactSpace S] [SigmaFinite (Measure.intensity P Φ)] (hΦ : AEMeasurable Φ P)
    (hk : Measurable (uncurry k)) {μ : Measure S} [SFinite μ]
    (hρ : ∀ K : Set S, IsCompact K →
      ∫⁻ x in K, ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂Measure.intensity P Φ ∂μ < ∞) :
    ∀ᵐ ω ∂P, ∀ W : Set S, IsCompact (closure W) → ∫⁻ x in W, shotNoiseField Φ k x ω ∂μ < ∞ := by
  let K := CompactExhaustion.choice S
  -- On each compact set of the exhaustion the integral has finite mean.
  have hK (n : ℕ) : ∀ᵐ ω ∂P, ∫⁻ x in K n, shotNoiseField Φ k x ω ∂μ < ∞ := by
    have hae := ae_lintegral_shotNoiseField_eq hΦ hk (μ.restrict (K n))
    refine ae_lt_top' (((Measure.measurable_lintegral (by fun_prop : Measurable fun p : S × ℝ≥0 ↦
      (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂μ.restrict (K n))).comp_aemeasurable hΦ).congr
      (hae.mono fun _ h ↦ h.symm)) ?_
    rw [lintegral_lintegral_shotNoiseField hΦ hk]
    exact (hρ _ (K.isCompact n)).ne
  filter_upwards [ae_all_iff.2 hK] with ω hω W hW
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hW
  exact (lintegral_mono_set (subset_closure.trans hn)).trans_lt (hω n)

end TauCeti.Probability
