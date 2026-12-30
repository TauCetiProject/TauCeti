/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.Intensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# The intensity measure of a Poisson random measure

The parameter `Λ` of a Poisson random measure `N` is its intensity measure: the mean count
`𝔼 N(B)` of every measurable set `B` is `Λ(B)`. No finiteness assumption on `Λ` is needed: on a
set of finite intensity the count is Poisson with mean `Λ(B)`, and on a set of infinite intensity
the count is almost surely infinite. For `f` integrable against `Λ`, the integral
`ω ↦ ∫ f d(N ω)` is integrable with mean `∫ f dΛ`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_apply`: `∫⁻ ω, N ω B ∂P = Λ B` for
  measurable `B`.
* `TauCeti.Probability.IsPoissonRandomMeasure.intensity_eq`: `intensity P N = Λ`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_eq_zero_iff`: almost surely no point lies in a
  null-measurable set if and only if its intensity is `0`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_ae_of_ae`: a property holding `Λ`-almost
  everywhere holds `N ω`-almost everywhere for almost every `ω`.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral`: Campbell's formula
  `𝔼 ∫ q dN = ∫ q dΛ` in `ℝ≥0∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_integrable`: `f` integrable against `Λ` is
  almost surely integrable against `N`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_integral_eq_of_ae_eq`: functions equal
  `Λ`-almost everywhere have almost surely equal integrals against `N`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integrable_integral`: `ω ↦ ∫ f d(N ω)` is
  integrable for `f` integrable against `Λ`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_integral`: Campbell's formula
  `𝔼 ∫ f dN = ∫ f dΛ` for `f` integrable against `Λ`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_measureReal`: the real-valued mean count of a
  measurable set is its real-valued intensity.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Chapter 3 and Proposition 2.7.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Definition 2.1.1, p. 29.
* The real-valued case of `IsPoissonRandomMeasure.integrable_integral` and
  `IsPoissonRandomMeasure.integral_integral`, with a measurability hypothesis, is formalized as
  `integrable_integral` and `integral_integral_eq` in PaperLib, file
  `PaperLib/Probability/StochasticGeometry/CampbellMecke/Basic.lean` of
  `google-deepmind/formal-papers` at commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, released
  under the Apache 2.0 license.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- The mean count of a Poisson random measure on a measurable set is the intensity of the set,
as an identity in `ℝ≥0∞`: both sides are infinite on a set of infinite intensity. -/
theorem IsPoissonRandomMeasure.lintegral_apply (h : IsPoissonRandomMeasure P N Λ) {B : Set X}
    (hB : MeasurableSet B) : ∫⁻ ω, N ω B ∂P = Λ B := by
  rcases eq_top_or_lt_top (Λ B) with hΛ | hΛ
  · have := h.isProbabilityMeasure
    rw [lintegral_congr_ae (h.ae_eq_top hB hΛ), lintegral_const, measure_univ, mul_one, hΛ]
  · have hlaw := h.hasLaw hB hΛ
    calc ∫⁻ ω, N ω B ∂P
        = ∫⁻ y, y ∂(P.map fun ω ↦ N ω B) := (lintegral_map' aemeasurable_id hlaw.aemeasurable).symm
      _ = ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure (Λ B).toNNReal := by
        rw [hlaw.map_eq]
        exact lintegral_map measurable_id (by fun_prop)
      _ = Λ B := by rw [lintegral_natCast_poissonMeasure, ENNReal.coe_toNNReal hΛ.ne]

/-- The intensity measure of a Poisson random measure is its parameter. -/
theorem IsPoissonRandomMeasure.intensity_eq (h : IsPoissonRandomMeasure P N Λ) :
    Measure.intensity P N = Λ :=
  Measure.ext fun _ hB ↦
    (Measure.intensity_apply h.measurable.aemeasurable hB).trans (h.lintegral_apply hB)

/-- A Poisson random measure almost surely has no point in a null-measurable set if and only if the
set has zero intensity. The set may have infinite intensity. -/
theorem IsPoissonRandomMeasure.ae_eq_zero_iff (h : IsPoissonRandomMeasure P N Λ) {B : Set X}
    (hB : NullMeasurableSet B Λ) : (∀ᵐ ω ∂P, N ω B = 0) ↔ Λ B = 0 := by
  rw [← h.intensity_eq] at hB ⊢
  exact (h.measurable.aemeasurable.intensity_apply_eq_zero_iff hB).symm

/-- A property holding `Λ`-almost everywhere holds `N ω`-almost everywhere for almost every `ω`.
-/
theorem IsPoissonRandomMeasure.ae_ae_of_ae (h : IsPoissonRandomMeasure P N Λ) {p : X → Prop}
    (hp : ∀ᵐ x ∂Λ, p x) : ∀ᵐ ω ∂P, ∀ᵐ x ∂N ω, p x := by
  rw [← h.intensity_eq, Measure.intensity_def] at hp
  exact Measure.ae_ae_of_ae_bind h.measurable.aemeasurable hp

/-- **Campbell's formula** for nonnegative functions: `𝔼 ∫ q dN = ∫ q dΛ`, an identity in
`ℝ≥0∞`. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.lintegral_lintegral (h : IsPoissonRandomMeasure P N Λ)
    {q : X → ℝ≥0∞} (hq : AEMeasurable q Λ) : ∫⁻ ω, ∫⁻ x, q x ∂N ω ∂P = ∫⁻ x, q x ∂Λ := by
  rw [← h.intensity_eq] at hq ⊢
  exact (Measure.lintegral_intensity h.measurable.aemeasurable hq).symm

section Integral

variable {E : Type*} [NormedAddCommGroup E]

/-- A function integrable against the intensity `Λ` of a Poisson random measure `N` is almost
surely integrable against `N`. -/
theorem IsPoissonRandomMeasure.ae_integrable (h : IsPoissonRandomMeasure P N Λ) {f : X → E}
    (hf : Integrable f Λ) : ∀ᵐ ω ∂P, Integrable f (N ω) := by
  rw [← h.intensity_eq, Measure.intensity_def] at hf
  exact ((Measure.integrable_bind_iff h.measurable.aemeasurable hf.1).mp hf).1

variable [NormedSpace ℝ E]

/-- Functions equal `Λ`-almost everywhere have almost surely equal integrals against a Poisson
random measure `N` with intensity `Λ`. -/
theorem IsPoissonRandomMeasure.ae_integral_eq_of_ae_eq (h : IsPoissonRandomMeasure P N Λ)
    {f g : X → E} (hfg : f =ᵐ[Λ] g) :
    (fun ω ↦ ∫ x, f x ∂N ω) =ᵐ[P] fun ω ↦ ∫ x, g x ∂N ω := by
  filter_upwards [h.ae_ae_of_ae hfg] with ω hω
  exact integral_congr_ae hω

/-- For `f` integrable against the intensity `Λ` of a Poisson random measure `N`, the integral
`ω ↦ ∫ f d(N ω)` is integrable. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.integrable_integral (h : IsPoissonRandomMeasure P N Λ)
    {f : X → E} (hf : Integrable f Λ) : Integrable (fun ω ↦ ∫ x, f x ∂N ω) P := by
  rw [← h.intensity_eq] at hf
  exact Measure.integrable_integral_intensity h.measurable.aemeasurable hf

/-- **Campbell's formula** for the mean: for `f` integrable against the intensity `Λ` of a Poisson
random measure `N`, `𝔼 ∫ f dN = ∫ f dΛ`. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.integral_integral (h : IsPoissonRandomMeasure P N Λ)
    {f : X → E} (hf : Integrable f Λ) : ∫ ω, ∫ x, f x ∂N ω ∂P = ∫ x, f x ∂Λ := by
  rw [← h.intensity_eq] at hf ⊢
  exact (Measure.integral_intensity h.measurable.aemeasurable hf).symm

/-- The real-valued mean count of a Poisson random measure on a measurable set is the real-valued
intensity of the set. On a set of infinite intensity the count is almost surely infinite, and both
sides are `0`. -/
theorem IsPoissonRandomMeasure.integral_measureReal (h : IsPoissonRandomMeasure P N Λ) {A : Set X}
    (hA : MeasurableSet A) : ∫ ω, (N ω).real A ∂P = Λ.real A := by
  by_cases hΛA : Λ A = ∞
  · rw [measureReal_def, hΛA, ENNReal.toReal_top]
    exact integral_eq_zero_of_ae <|
      (h.ae_eq_top hA hΛA).mono fun ω hω ↦ by simp [measureReal_def, hω]
  have hi : Integrable (A.indicator (1 : X → ℝ)) Λ :=
    (integrable_indicator_iff hA).2 (integrableOn_const hΛA)
  simpa only [integral_indicator_one hA] using h.integral_integral hi

end Integral

end TauCeti.Probability
