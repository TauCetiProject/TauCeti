/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
public import TauCeti.Probability.RandomMeasure.Intensity

/-!
# The intensity of a random finite configuration

A random finite configuration `X : Ω → Finset S` has intensity `ρ · μ` on a window `W` when
Campbell's formula `𝔼 ∑_{u ∈ X} g(u) = ∫_W g ρ dμ` holds for every measurable `g ≥ 0`
(`TauCeti.HasIntensity`). Equivalently, the mean of the counting measure `∑_{u ∈ X} δ_u` is the
measure with density `ρ` with respect to `μ` restricted to `W`. Campbell's formula then extends to
functions with values in a normed space that are integrable against the intensity.

The density `ρ` takes values in `ℝ≥0∞`; it may be infinite on a set of positive measure.

## Main definitions

* `TauCeti.HasIntensity P X μ W ρ`: the random configuration `X` has intensity `ρ · μ` on `W`.

## Main results

* `TauCeti.hasIntensity_iff`, `TauCeti.HasIntensity.measurable`,
  `TauCeti.HasIntensity.measurable_density`, `TauCeti.HasIntensity.lintegral_sum`: the defining
  properties and their extension to a.e. measurable integrands.
* `TauCeti.HasIntensity.congr` and `TauCeti.hasIntensity_map_iff`: transfer intensity across
  almost sure equality and to the law of a configuration.
* `TauCeti.hasIntensity_iff_intensity_eq` and `TauCeti.HasIntensity.intensity_eq`: the
  characterisation by the intensity measure.
* `TauCeti.hasIntensity_withDensity_one_iff`: a density can be moved into the reference measure.
* `Measurable.sum_dirac_config` and `AEMeasurable.sum_dirac_config`: forming the counting measure
  preserves measurability and almost everywhere measurability.
* `TauCeti.lintegral_sum_config` and `TauCeti.integral_sum_config`: the mean of a sum is the
  integral against the intensity measure.
* `MeasureTheory.Integrable.sum_config`: the sum of a function integrable against the mean counting
  measure is integrable.
* `TauCeti.HasIntensity.integrable_sum` and `TauCeti.HasIntensity.integral_sum`: Campbell's formula
  for Bochner integrals.

## References

* J. Møller and R. P. Waagepetersen, Modern statistics for spatial point processes, *Scand. J.
  Statist.* 34 (2007), 643–684, formula (4).
-/

public section

open MeasureTheory
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
  {X : Ω → Finset S} {μ : Measure S} {W : Set S} {ρ : S → ℝ≥0∞}

/-- The random finite configuration `X` has **intensity** `ρ · μ` on the window `W`: `X` and `ρ` are
measurable and `𝔼 ∑_{u ∈ X} g(u) = ∫_W g ρ dμ` for every measurable `g ≥ 0`. -/
def HasIntensity (P : Measure Ω) (X : Ω → Finset S) (μ : Measure S) (W : Set S) (ρ : S → ℝ≥0∞) :
    Prop :=
  Measurable X ∧ Measurable ρ ∧ ∀ g : S → ℝ≥0∞, Measurable g →
    ∫⁻ ω, ∑ u ∈ X ω, g u ∂P = ∫⁻ u in W, g u * ρ u ∂μ

/-- The defining property of `TauCeti.HasIntensity`. -/
theorem hasIntensity_iff :
    HasIntensity P X μ W ρ ↔ Measurable X ∧ Measurable ρ ∧ ∀ g : S → ℝ≥0∞, Measurable g →
      ∫⁻ ω, ∑ u ∈ X ω, g u ∂P = ∫⁻ u in W, g u * ρ u ∂μ :=
  (Iff.rfl)

/-- A configuration with intensity `1` with respect to the measure `ρ · μ` restricted to `W` is a
configuration with intensity `ρ` with respect to `μ` on `W`. -/
theorem hasIntensity_withDensity_one_iff (hρ : Measurable ρ) :
    HasIntensity P X ((μ.restrict W).withDensity ρ) Set.univ 1 ↔ HasIntensity P X μ W ρ := by
  simp only [hasIntensity_iff, measurable_one, hρ, true_and, Pi.one_apply, mul_one,
    Measure.restrict_univ]
  refine and_congr_right fun _ ↦ forall₂_congr fun g hg ↦ ?_
  simp only [lintegral_withDensity_eq_lintegral_mul _ hρ hg, Pi.mul_apply, mul_comm (ρ _)]

namespace HasIntensity

/-- A random configuration with an intensity is measurable. -/
protected theorem measurable (h : HasIntensity P X μ W ρ) : Measurable X :=
  (hasIntensity_iff.1 h).1

/-- The density of the intensity of a random configuration is measurable. -/
theorem measurable_density (h : HasIntensity P X μ W ρ) : Measurable ρ :=
  (hasIntensity_iff.1 h).2.1

/-- Almost surely equal measurable configurations have the same intensity. -/
theorem congr (h : HasIntensity P X μ W ρ) {X' : Ω → Finset S} (hX' : Measurable X')
    (hXX' : X =ᵐ[P] X') : HasIntensity P X' μ W ρ := by
  refine hasIntensity_iff.2 ⟨hX', h.measurable_density, fun g hg ↦ ?_⟩
  refine Eq.trans (lintegral_congr_ae ?_) ((hasIntensity_iff.1 h).2.2 g hg)
  filter_upwards [hXX'] with ω hω using by rw [hω]

/-- **Campbell's formula** for a function a.e. measurable against the intensity. -/
theorem lintegral_sum (h : HasIntensity P X μ W ρ) {g : S → ℝ≥0∞}
    (hg : AEMeasurable g ((μ.restrict W).withDensity ρ)) :
    ∫⁻ ω, ∑ u ∈ X ω, g u ∂P = ∫⁻ u in W, g u * ρ u ∂μ := by
  classical
  -- Bound the sum pointwise, since without a measurable diagonal it need not be measurable.
  obtain ⟨s, hs, hms, hnull⟩ := exists_measurable_superset_of_null hg.ae_eq_mk
  let G (c : ℝ≥0∞) (u : S) := if u ∈ s then c else hg.mk g u
  have heq (c : ℝ≥0∞) : ∫⁻ ω, ∑ u ∈ X ω, G c u ∂P = ∫⁻ u in W, g u * ρ u ∂μ := by
    have hm : Measurable (G c) := .ite hms measurable_const hg.measurable_mk
    rw [(hasIntensity_iff.1 h).2.2 _ hm]
    have hae : G c =ᵐ[(μ.restrict W).withDensity ρ] g := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull, hg.ae_eq_mk] with u hu he
      simp [G, hu, he]
    have he := lintegral_congr_ae hae
    rw [lintegral_withDensity_eq_lintegral_mul _ h.measurable_density hm,
      lintegral_withDensity_eq_lintegral_mul₀' h.measurable_density.aemeasurable hg] at he
    simpa only [Pi.mul_apply, mul_comm (ρ _)] using he
  have hbound (u : S) : G 0 u ≤ g u ∧ g u ≤ G ∞ u := by
    by_cases hu : u ∈ s
    · simp [G, hu]
    · have he : g u = hg.mk g u := by_contra fun hn ↦ hu (hs hn)
      simp [G, hu, he]
  apply le_antisymm
  · rw [← heq ∞]
    exact lintegral_mono fun ω ↦ Finset.sum_le_sum fun u _ ↦ (hbound u).2
  · rw [← heq 0]
    exact lintegral_mono fun ω ↦ Finset.sum_le_sum fun u _ ↦ (hbound u).1

end HasIntensity

variable [MeasurableEq S]

/-- A measurable configuration has the same intensity as the identity under its law. -/
theorem hasIntensity_map_iff (hX : Measurable X) :
    HasIntensity (P.map X) id μ W ρ ↔ HasIntensity P X μ W ρ := by
  simp only [hasIntensity_iff, measurable_id, hX, true_and, id_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun g hg ↦ ?_
  rw [lintegral_map (measurable_sum_config hg) hX]

/-- The counting measure `∑_{u ∈ X} δ_u` of a measurable random configuration is a random
measure. -/
theorem _root_.Measurable.sum_dirac_config (hX : Measurable X) :
    Measurable fun ω ↦ ∑ u ∈ X ω, Measure.dirac u :=
  (measurable_sum_config Measure.measurable_dirac).comp hX

/-- The counting measure of an a.e. measurable configuration is a.e. measurable. -/
theorem _root_.AEMeasurable.sum_dirac_config (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ ∑ u ∈ X ω, Measure.dirac u) P :=
  (measurable_sum_config Measure.measurable_dirac).comp_aemeasurable hX

/-- The mean of `∑_{u ∈ X} g(u)` is the integral of `g ≥ 0` against the intensity measure of the
random counting measure `∑_{u ∈ X} δ_u`. -/
theorem lintegral_sum_config (hX : AEMeasurable X P) {g : S → ℝ≥0∞}
    (hg : AEMeasurable g (Measure.intensity P fun ω ↦ ∑ u ∈ X ω, Measure.dirac u)) :
    ∫⁻ ω, ∑ u ∈ X ω, g u ∂P =
      ∫⁻ u, g u ∂Measure.intensity P fun ω ↦ ∑ u ∈ X ω, Measure.dirac u := by
  simp [Measure.lintegral_intensity hX.sum_dirac_config hg]

/-- If `f` is integrable against the intensity measure of the random counting measure
`∑_{u ∈ X} δ_u`, then `∑_{u ∈ X} f(u)` is integrable. -/
theorem _root_.MeasureTheory.Integrable.sum_config [TopologicalSpace E]
    [ESeminormedAddCommMonoid E] [ContinuousAdd E] {f : S → E}
    (hf : Integrable f (Measure.intensity P fun ω ↦ ∑ u ∈ X ω, Measure.dirac u))
    (hX : AEMeasurable X P) :
    Integrable (fun ω ↦ ∑ u ∈ X ω, f u) P := by
  -- Almost surely no point of `X` lies where `f` differs from its measurable representative.
  have hae : ∀ᵐ ω ∂P, ∑ u ∈ X ω, hf.1.mk f u = ∑ u ∈ X ω, f u := by
    have h : ∀ᵐ u ∂P.bind fun ω ↦ ∑ u ∈ X ω, Measure.dirac u, f u = hf.1.mk f u := by
      rw [← Measure.intensity_def]
      exact hf.1.ae_eq_mk
    filter_upwards [Measure.ae_ae_of_ae_bind hX.sum_dirac_config h] with ω hω
    simp only [ae_finsetSum_measure_iff, ae_dirac_eq, Filter.eventually_pure] at hω
    exact (Finset.sum_congr rfl hω).symm
  have hm := hf.1.stronglyMeasurable_mk
  refine .congr ⟨hm.sum_config.aestronglyMeasurable.comp_aemeasurable hX, ?_⟩ hae
  exact hasFiniteIntegral_iff_eNorm.2 <| (lintegral_mono fun ω ↦ eNorm_sum_le _ _).trans_lt <|
    (lintegral_sum_config hX hm.eNorm.aemeasurable).trans_lt <|
      hasFiniteIntegral_iff_eNorm.1 (hf.congr hf.1.ae_eq_mk).2

/-- The mean of a configuration sum is the Bochner integral against the mean counting measure. -/
theorem integral_sum_config [NormedAddCommGroup E] [NormedSpace ℝ E] (hX : AEMeasurable X P)
    {f : S → E} (hf : Integrable f (Measure.intensity P fun ω ↦ ∑ u ∈ X ω, Measure.dirac u)) :
    ∫ ω, ∑ u ∈ X ω, f u ∂P =
      ∫ u, f u ∂Measure.intensity P fun ω ↦ ∑ u ∈ X ω, Measure.dirac u := by
  by_cases hE : CompleteSpace E
  · rw [Measure.integral_intensity hX.sum_dirac_config hf]
    simp [integral_finsetSum_measure fun _ _ ↦ integrable_dirac eNorm_lt_top]
  · simp [integral_of_not_completeSpace hE]

/-- A random configuration `X` has intensity `ρ · μ` on `W` exactly when `X` and `ρ` are measurable
and the intensity measure of the random counting measure `∑_{u ∈ X} δ_u` has density `ρ` with
respect to `μ` restricted to `W`. -/
theorem hasIntensity_iff_intensity_eq :
    HasIntensity P X μ W ρ ↔ Measurable X ∧ Measurable ρ ∧
      Measure.intensity P (fun ω ↦ ∑ u ∈ X ω, Measure.dirac u) =
        (μ.restrict W).withDensity ρ := by
  refine hasIntensity_iff.trans <| and_congr_right fun hX ↦ and_congr_right fun hρ ↦ ?_
  refine .trans (forall₂_congr fun g hg ↦ ?_) (Measure.ext_iff_lintegral _).symm
  simp only [lintegral_sum_config hX.aemeasurable hg.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hρ hg, Pi.mul_apply, mul_comm (ρ _)]

namespace HasIntensity

variable {f : S → E}

/-- The intensity measure of the random counting measure of a configuration with intensity. -/
theorem intensity_eq (h : HasIntensity P X μ W ρ) :
    Measure.intensity P (fun ω ↦ ∑ u ∈ X ω, Measure.dirac u) = (μ.restrict W).withDensity ρ :=
  (hasIntensity_iff_intensity_eq.1 h).2.2

/-- **Campbell's formula, integrability**: if `f` is integrable against the intensity of the random
configuration `X`, then `∑_{u ∈ X} f(u)` is integrable. -/
theorem integrable_sum [TopologicalSpace E] [ESeminormedAddCommMonoid E] [ContinuousAdd E]
    (h : HasIntensity P X μ W ρ)
    (hf : Integrable f ((μ.restrict W).withDensity ρ)) :
    Integrable (fun ω ↦ ∑ u ∈ X ω, f u) P :=
  .sum_config (h.intensity_eq ▸ hf) h.measurable.aemeasurable

/-- **Campbell's formula** for Bochner integrals: if `f` is integrable against the intensity of the
random configuration `X`, then `𝔼 ∑_{u ∈ X} f(u)` is the integral of `f` against the intensity. -/
theorem integral_sum [NormedAddCommGroup E] [NormedSpace ℝ E] (h : HasIntensity P X μ W ρ)
    (hf : Integrable f ((μ.restrict W).withDensity ρ)) :
    ∫ ω, ∑ u ∈ X ω, f u ∂P = ∫ u, f u ∂(μ.restrict W).withDensity ρ := by
  rw [← h.intensity_eq]
  exact integral_sum_config h.measurable.aemeasurable (h.intensity_eq ▸ hf)

end HasIntensity

end TauCeti
