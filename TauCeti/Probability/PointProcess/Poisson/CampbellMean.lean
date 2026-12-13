/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# The mean of an integral against a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`. For a real
function `f` integrable against `Λ`, the random variable `ω ↦ ∫ f d(N ω)` is integrable and its
mean is `∫ f dΛ`. No σ-finiteness of `Λ` is assumed. The proof applies Campbell's formula
`E ∫ g dN = ∫ g dΛ` for `g ≥ 0` to the positive and negative parts of `f`.

## Main statements

* `TauCeti.Probability.IsPoissonRandomMeasure.integrable_integral`: `ω ↦ ∫ f d(N ω)` is
  integrable.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_integral`: `E ∫ f dN = ∫ f dΛ`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University
  Press, 2017; authors' version of 21 August 2017 (open PDF on the authors' pages).
  Proposition 2.7 (p. 13).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- Campbell's formula in real form: for a measurable `g ≥ 0` with `∫ g dΛ < ∞`, the real random
variable `(∫ g dN).toReal` is integrable with mean `(∫ g dΛ).toReal`. -/
private theorem IsPoissonRandomMeasure.integrable_toReal_lintegral
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hfin : ∫⁻ x, g x ∂Λ ≠ ∞) :
    Integrable (fun ω => (∫⁻ x, g x ∂N ω).toReal) P ∧
      ∫ ω, (∫⁻ x, g x ∂N ω).toReal ∂P = (∫⁻ x, g x ∂Λ).toReal := by
  have hcamp : ∫⁻ ω, ∫⁻ x, g x ∂N ω ∂P = ∫⁻ x, g x ∂Λ := by
    rw [← Measure.lintegral_intensity h.measurable.aemeasurable (by
      rw [h.intensity_eq]; exact hg.aemeasurable), h.intensity_eq]
  have hm : Measurable fun ω => ∫⁻ x, g x ∂N ω :=
    (Measure.measurable_lintegral hg).comp h.measurable
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by rwa [hcamp]), ?_⟩
  rw [integral_toReal hm.aemeasurable (MeasureTheory.ae_lt_top hm (by rwa [hcamp])), hcamp]

/-- The mean formula for a strongly measurable `f`. -/
private theorem IsPoissonRandomMeasure.integrable_integral_of_stronglyMeasurable
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hfm : StronglyMeasurable f)
    (hf : Integrable f Λ) :
    Integrable (fun ω => ∫ x, f x ∂N ω) P ∧ ∫ ω, ∫ x, f x ∂N ω ∂P = ∫ x, f x ∂Λ := by
  have hpos := h.integrable_toReal_lintegral hfm.measurable.ennreal_ofReal hf.lintegral_lt_top.ne
  have hneg := h.integrable_toReal_lintegral (g := fun x => ENNReal.ofReal (-f x))
    hfm.measurable.neg.ennreal_ofReal
    hf.neg.lintegral_lt_top.ne
  have hint : ∀ᵐ ω ∂P, Integrable f (N ω) :=
    (h.integrable_dichotomy hfm.aestronglyMeasurable).1 ((lintegral_mono fun x =>
      min_le_left _ _).trans_lt (hasFiniteIntegral_iff_eNorm.mp hf.2))
  have heq : (fun ω => ∫ x, f x ∂N ω) =ᵐ[P] fun ω =>
      (∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂N ω).toReal :=
    hint.mono fun ω hω => integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
  refine ⟨(hpos.1.sub hneg.1).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hpos.1 hneg.1, hpos.2, hneg.2,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

/-- The mean formula on the almost sure event where `f` agrees with a strongly measurable
function against `N ω`. -/
private theorem IsPoissonRandomMeasure.integrable_integral_and_integral_integral
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Integrable f Λ) :
    Integrable (fun ω => ∫ x, f x ∂N ω) P ∧ ∫ ω, ∫ x, f x ∂N ω ∂P = ∫ x, f x ∂Λ := by
  have hmk := hf.1.ae_eq_mk
  have heq : (fun ω => ∫ x, f x ∂N ω) =ᵐ[P] fun ω => ∫ x, hf.1.mk f x ∂N ω :=
    (h.ae_ae_of_ae hmk).mono fun ω hω => integral_congr_ae hω
  obtain ⟨hi, hm⟩ := h.integrable_integral_of_stronglyMeasurable hf.1.stronglyMeasurable_mk
    (hf.congr hmk)
  exact ⟨hi.congr heq.symm, by rw [integral_congr_ae heq, hm, integral_congr_ae hmk]⟩

/-- For `f` integrable against the intensity `Λ`, the integral `ω ↦ ∫ f d(N ω)` against a
Poisson random measure `N` is integrable. -/
theorem IsPoissonRandomMeasure.integrable_integral (h : IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ} (hf : Integrable f Λ) : Integrable (fun ω => ∫ x, f x ∂N ω) P :=
  (h.integrable_integral_and_integral_integral hf).1

/-- **Campbell's formula for the mean.** For `f` integrable against the intensity `Λ`, the mean
of the integral `∫ f dN` against a Poisson random measure `N` is `∫ f dΛ`. -/
theorem IsPoissonRandomMeasure.integral_integral (h : IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ} (hf : Integrable f Λ) : ∫ ω, ∫ x, f x ∂N ω ∂P = ∫ x, f x ∂Λ :=
  (h.integrable_integral_and_integral_integral hf).2

end TauCeti.Probability
