/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomMeasure.Intensity
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Campbell's formula for real integrals

For a random measure `N : Ω → Measure X` on a measure space `(Ω, P)` and a real function `f`
integrable against the intensity `intensity P N`, the random variable `ω ↦ ∫ f d(N ω)` is
integrable and `∫ f d(intensity P N) = ∫ (∫ f dN) dP`. This is the Bochner form of the formula
`MeasureTheory.Measure.lintegral_intensity` for nonnegative functions. No finiteness of the
intensity is assumed.

## Main statements

* `MeasureTheory.Measure.integrable_integral_intensity`: `ω ↦ ∫ f d(N ω)` is integrable.
* `MeasureTheory.Measure.integral_intensity`: `∫ f d(intensity P N) = ∫ (∫ f dN) dP`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X}

/-- Campbell's formula in real form: for a measurable `g ≥ 0` of finite intensity integral, the
real random variable `(∫ g dN).toReal` is integrable with mean `(∫ g d(intensity P N)).toReal`. -/
private theorem integrable_toReal_lintegral_intensity (hN : AEMeasurable N P) {g : X → ℝ≥0∞}
    (hg : Measurable g) (hfin : ∫⁻ x, g x ∂intensity P N ≠ ∞) :
    Integrable (fun ω => (∫⁻ x, g x ∂N ω).toReal) P ∧
      ∫ ω, (∫⁻ x, g x ∂N ω).toReal ∂P = (∫⁻ x, g x ∂intensity P N).toReal := by
  rw [lintegral_intensity hN hg.aemeasurable] at hfin ⊢
  have hm : AEMeasurable (fun ω => ∫⁻ x, g x ∂N ω) P :=
    (measurable_lintegral hg).comp_aemeasurable hN
  exact ⟨integrable_toReal_of_lintegral_ne_top hm hfin,
    integral_toReal hm (MeasureTheory.ae_lt_top' hm hfin)⟩

/-- Campbell's formula in Bochner form for a strongly measurable `f`. -/
private theorem integrable_integral_and_integral_of_stronglyMeasurable (hN : AEMeasurable N P)
    {f : X → ℝ} (hfm : StronglyMeasurable f) (hf : Integrable f (intensity P N)) :
    Integrable (fun ω => ∫ x, f x ∂N ω) P ∧ ∫ ω, ∫ x, f x ∂N ω ∂P = ∫ x, f x ∂intensity P N := by
  have hpos := integrable_toReal_lintegral_intensity hN hfm.measurable.ennreal_ofReal
    hf.lintegral_lt_top.ne
  have hneg := integrable_toReal_lintegral_intensity hN (g := fun x => ENNReal.ofReal (-f x))
    hfm.measurable.neg.ennreal_ofReal hf.neg.lintegral_lt_top.ne
  -- almost surely `f` is integrable against `N ω`, as `E ∫ ‖f‖ dN = ∫ ‖f‖ d(intensity P N) < ∞`
  have hint : ∀ᵐ ω ∂P, Integrable f (N ω) := by
    have hm : AEMeasurable (fun ω => ∫⁻ x, ‖f x‖ₑ ∂N ω) P :=
      (measurable_lintegral hfm.measurable.eNorm).comp_aemeasurable hN
    have hfin : ∫⁻ ω, ∫⁻ x, ‖f x‖ₑ ∂N ω ∂P ≠ ∞ := by
      rw [← lintegral_intensity hN hfm.measurable.eNorm.aemeasurable]
      exact (hasFiniteIntegral_iff_eNorm.mp hf.2).ne
    filter_upwards [MeasureTheory.ae_lt_top' hm hfin] with ω hω
    exact ⟨hfm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr hω⟩
  have heq : (fun ω => ∫ x, f x ∂N ω) =ᵐ[P] fun ω =>
      (∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂N ω).toReal :=
    hint.mono fun ω hω => integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
  refine ⟨(hpos.1.sub hneg.1).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hpos.1 hneg.1, hpos.2, hneg.2,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

/-- Campbell's formula in Bochner form, with the integrability of `ω ↦ ∫ f d(N ω)`. -/
private theorem integrable_integral_and_integral (hN : AEMeasurable N P) {f : X → ℝ}
    (hf : Integrable f (intensity P N)) :
    Integrable (fun ω => ∫ x, f x ∂N ω) P ∧ ∫ ω, ∫ x, f x ∂N ω ∂P = ∫ x, f x ∂intensity P N := by
  have hmk := hf.1.ae_eq_mk
  have hbind : ∀ᵐ x ∂P.bind N, f x = hf.1.mk f x := by rwa [← intensity_def]
  have heq : (fun ω => ∫ x, f x ∂N ω) =ᵐ[P] fun ω => ∫ x, hf.1.mk f x ∂N ω :=
    (ae_ae_of_ae_bind hN hbind).mono fun ω hω => integral_congr_ae hω
  obtain ⟨hi, hm⟩ := integrable_integral_and_integral_of_stronglyMeasurable hN
    hf.1.stronglyMeasurable_mk (hf.congr hmk)
  exact ⟨hi.congr heq.symm, by rw [integral_congr_ae heq, hm, integral_congr_ae hmk]⟩

/-- For a real `f` integrable against the intensity of a random measure `N`, the integral
`ω ↦ ∫ f d(N ω)` is integrable. -/
theorem integrable_integral_intensity (hN : AEMeasurable N P) {f : X → ℝ}
    (hf : Integrable f (intensity P N)) : Integrable (fun ω => ∫ x, f x ∂N ω) P :=
  (integrable_integral_and_integral hN hf).1

/-- **Campbell's formula** in Bochner form: `∫ f d(intensity P N) = 𝔼 ∫ f dN` for a real `f`
integrable against the intensity. -/
theorem integral_intensity (hN : AEMeasurable N P) {f : X → ℝ}
    (hf : Integrable f (intensity P N)) :
    ∫ x, f x ∂intensity P N = ∫ ω, ∫ x, f x ∂N ω ∂P :=
  (integrable_integral_and_integral hN hf).2.symm

end MeasureTheory.Measure
