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
  properties.
* `TauCeti.hasIntensity_iff_intensity_eq` and `TauCeti.HasIntensity.intensity_eq`: the
  characterisation by the intensity measure.
* `TauCeti.hasIntensity_withDensity_one_iff`: a density can be moved into the reference measure.
* `MeasureTheory.StronglyMeasurable.sum_config`: the sum of a strongly measurable function over the
  points of a configuration is strongly measurable.
* `Measurable.sum_dirac_config` and `TauCeti.lintegral_sum_config`: the counting measure of a
  measurable configuration is measurable, and the mean of `∑_{u ∈ X} g(u)` is the integral of `g`
  against its intensity measure.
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

/-- **Campbell's formula** for a measurable function `g ≥ 0`. -/
theorem lintegral_sum (h : HasIntensity P X μ W ρ) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∑ u ∈ X ω, g u ∂P = ∫⁻ u in W, g u * ρ u ∂μ :=
  (hasIntensity_iff.1 h).2.2 g hg

end HasIntensity

variable [MeasurableEq S]

/-- For a measurable diagonal and a strongly measurable `f`, the sum `x ↦ ∑_{u ∈ x} f(u)` over the
points of a configuration is strongly measurable. -/
theorem _root_.MeasureTheory.StronglyMeasurable.sum_config {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {f : S → M} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun x : Finset S ↦ ∑ u ∈ x, f u := by
  classical
  -- Approximate `f` by simple functions and count the points in each fibre, at most `n` times.
  let R (n : ℕ) : Finset M := (hf.approx n).range
  let N (n : ℕ) (x : Finset S) (c : R n) : ℕ := ∑ u ∈ x, if hf.approx n u = c then 1 else 0
  let F (n : ℕ) (k : R n → ℕ) : M := ∑ c, min n (k c) • (c : M)
  have hN (n : ℕ) : Measurable (N n) := .of_eval fun c ↦ measurable_sum_config
    (.ite ((hf.approx n).measurableSet_fiber c) measurable_const measurable_const)
  have hfin (n : ℕ) : (Set.range (F n ∘ N n)).Finite := by
    refine (Set.finite_range fun k : R n → Fin (n + 1) ↦ ∑ c, (k c : ℕ) • (c : M)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨fun c ↦ ⟨min n (N n x c), by lia⟩, rfl⟩
  refine ⟨fun n ↦ ⟨F n ∘ N n, fun m ↦ hN n (Set.to_countable (F n ⁻¹' {m})).measurableSet, hfin n⟩,
    fun x ↦ ?_⟩
  refine (tendsto_finsetSum x fun u _ ↦ hf.tendsto_approx u).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop x.card] with n hn
  have hle (c : R n) : N n x c ≤ n := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun u _ ↦ ?_).trans (by simpa using hn)
    split_ifs <;> simp
  change _ = ∑ c : R n, min n (N n x c) • (c : M)
  simp only [min_eq_right (hle _), N, Finset.sum_smul, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_coe_sort (R n) fun c ↦ if hf.approx n u = c then c else 0]
  simp [R]

/-- The counting measure `∑_{u ∈ X} δ_u` of a measurable random configuration is a random
measure. -/
theorem _root_.Measurable.sum_dirac_config (hX : Measurable X) :
    Measurable fun ω ↦ ∑ u ∈ X ω, Measure.dirac u :=
  (measurable_sum_config Measure.measurable_dirac).comp hX

/-- The mean of `∑_{u ∈ X} g(u)` is the integral of `g ≥ 0` against the intensity measure of the
random counting measure `∑_{u ∈ X} δ_u`. -/
theorem lintegral_sum_config (hX : Measurable X) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∑ u ∈ X ω, g u ∂P =
      ∫⁻ u, g u ∂Measure.intensity P fun ω ↦ ∑ u ∈ X ω, Measure.dirac u := by
  simp [Measure.lintegral_intensity hX.sum_dirac_config.aemeasurable hg.aemeasurable]

/-- If `f` is integrable against the intensity measure of the random counting measure
`∑_{u ∈ X} δ_u`, then `∑_{u ∈ X} f(u)` is integrable. -/
theorem _root_.MeasureTheory.Integrable.sum_config [NormedAddCommGroup E] {f : S → E}
    (hf : Integrable f (Measure.intensity P fun ω ↦ ∑ u ∈ X ω, Measure.dirac u))
    (hX : Measurable X) :
    Integrable (fun ω ↦ ∑ u ∈ X ω, f u) P := by
  classical
  -- Almost surely no point of `X` lies where `f` differs from its measurable representative.
  obtain ⟨A, hfA, hA, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hf.1.ae_eq_mk)
  have hg : Measurable (A.indicator (1 : S → ℝ≥0∞)) := measurable_one.indicator hA
  have hae : ∀ᵐ ω ∂P, ∑ u ∈ X ω, hf.1.mk f u = ∑ u ∈ X ω, f u := by
    have h0 := (lintegral_sum_config hX hg).trans ((lintegral_indicator_one hA).trans hA0)
    filter_upwards [(lintegral_eq_zero_iff ((measurable_sum_config hg).comp hX)).1 h0] with ω hω
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    by_contra hne
    have := Finset.sum_eq_zero_iff.1 hω u hu
    simp [hfA (Ne.symm hne)] at this
  have hm := hf.1.stronglyMeasurable_mk
  refine .congr ⟨(hm.sum_config.comp_measurable hX).aestronglyMeasurable, ?_⟩ hae
  exact hasFiniteIntegral_iff_eNorm.2 <| (lintegral_mono fun ω ↦ eNorm_sum_le _ _).trans_lt <|
    (lintegral_sum_config hX hm.eNorm).trans_lt <|
      hasFiniteIntegral_iff_eNorm.1 (hf.congr hf.1.ae_eq_mk).2

/-- A random configuration `X` has intensity `ρ · μ` on `W` exactly when `X` and `ρ` are measurable
and the intensity measure of the random counting measure `∑_{u ∈ X} δ_u` has density `ρ` with
respect to `μ` restricted to `W`. -/
theorem hasIntensity_iff_intensity_eq :
    HasIntensity P X μ W ρ ↔ Measurable X ∧ Measurable ρ ∧
      Measure.intensity P (fun ω ↦ ∑ u ∈ X ω, Measure.dirac u) =
        (μ.restrict W).withDensity ρ := by
  refine hasIntensity_iff.trans <| and_congr_right fun hX ↦ and_congr_right fun hρ ↦ ?_
  refine .trans (forall₂_congr fun g hg ↦ ?_) (Measure.ext_iff_lintegral _).symm
  simp only [lintegral_sum_config hX hg, lintegral_withDensity_eq_lintegral_mul _ hρ hg,
    Pi.mul_apply, mul_comm (ρ _)]

namespace HasIntensity

variable [NormedAddCommGroup E] {f : S → E}

/-- The intensity measure of the random counting measure of a configuration with intensity. -/
theorem intensity_eq (h : HasIntensity P X μ W ρ) :
    Measure.intensity P (fun ω ↦ ∑ u ∈ X ω, Measure.dirac u) = (μ.restrict W).withDensity ρ :=
  (hasIntensity_iff_intensity_eq.1 h).2.2

/-- **Campbell's formula, integrability**: if `f` is integrable against the intensity of the random
configuration `X`, then `∑_{u ∈ X} f(u)` is integrable. -/
theorem integrable_sum (h : HasIntensity P X μ W ρ)
    (hf : Integrable f ((μ.restrict W).withDensity ρ)) :
    Integrable (fun ω ↦ ∑ u ∈ X ω, f u) P :=
  .sum_config (h.intensity_eq ▸ hf) h.measurable

/-- **Campbell's formula** for Bochner integrals: if `f` is integrable against the intensity of the
random configuration `X`, then `𝔼 ∑_{u ∈ X} f(u)` is the integral of `f` against the intensity. -/
theorem integral_sum [NormedSpace ℝ E] (h : HasIntensity P X μ W ρ)
    (hf : Integrable f ((μ.restrict W).withDensity ρ)) :
    ∫ ω, ∑ u ∈ X ω, f u ∂P = ∫ u, f u ∂(μ.restrict W).withDensity ρ := by
  by_cases hE : CompleteSpace E
  · rw [← h.intensity_eq, Measure.integral_intensity
      h.measurable.sum_dirac_config.aemeasurable (h.intensity_eq ▸ hf)]
    simp [integral_finsetSum_measure fun _ _ ↦ integrable_dirac eNorm_lt_top]
  · simp [integral_of_not_completeSpace hE]

end HasIntensity

end TauCeti
