/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric

/-!
# Uniqueness from weighted hyperbolic secant integrals

The averages with kernel `exp (-z t) / (2 cosh (π t))` determine a bounded continuous
function with values in a complex Banach space. In the modular commutation argument
this recovers individual matrix coefficients from their averages. A set of real
parameters with a limit point in `(-π, π)` suffices. On the imaginary axis the
analytic continuation gives the Fourier transform of the function multiplied by
the kernel at zero.

The argument follows M. A. Rieffel and A. van Daele, *A bounded operator approach to
Tomita–Takesaki theory*, Pacific J. Math. 69 (1977), Lemma 4.8.
-/

-- The Fourier argument adapts Bora Basa's earlier Lean proof `coshFourierUniqueness`.

open MeasureTheory Set Filter
open scoped Real Topology FourierTransform

namespace Complex

private noncomputable def weightedSech (z : ℂ) (t : ℝ) : ℂ :=
  exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ))

private theorem weightedSech_den_ne (t : ℝ) : 2 * (Real.cosh (π * t) : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

private theorem continuous_weightedSech (z : ℂ) : Continuous (weightedSech z) :=
  Continuous.div (by fun_prop) (by fun_prop) weightedSech_den_ne

/-- On a closed substrip the two real endpoint weights give a common integrable bound. -/
private theorem exists_integrable_bound_weightedSech {r : ℝ} (hr : |r| < π) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ t : ℝ, ∀ z : ℂ, |z.re| ≤ r → ‖weightedSech z t‖ ≤ B t := by
  have hi (s : ℝ) (hs : |s| < π) : Integrable (weightedSech s) := by
    have h : |(↑(-s / (2 * π) : ℝ) : ℂ).re| < (↑(1 / 2 : ℝ) : ℂ).re := by
      rw [ofReal_re, ofReal_re, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)]
      field_simp
      exact hs
    refine (((integrable_exp_div_cosh_cpow h).comp_mul_left' Real.pi_ne_zero).const_mul
      (1 / 2 : ℂ)).congr (ae_of_all _ fun t => ?_)
    simp only [weightedSech, ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat, ofReal_neg,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show 2 * (-s / (2 * (π : ℂ))) * (π * t) = -(s : ℂ) * t by field_simp]
    ring
  refine ⟨_, (hi r hr).norm.add
    (hi (-r) (by rwa [abs_neg])).norm, ?_⟩
  intro t z hz
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  simp only [weightedSech, Pi.add_apply, norm_div, norm_exp, re_mul_ofReal, neg_re, ofReal_re]
  rcases le_total t 0 with ht | ht
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (neg_le_neg hu) ht)) (norm_nonneg _)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hl) ht)) (norm_nonneg _)

end Complex

open Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g h : ℝ → E}

/-- An essentially bounded measurable function has absolutely convergent weighted integrals
depending analytically on the parameter throughout the open strip `|Re z| < π`.
For an incomplete target the Bochner integral is zero by convention. -/
public theorem MeasureTheory.AEStronglyMeasurable.integrable_and_analyticOnNhd_weightedSech
    (hg : AEStronglyMeasurable g) {C : ℝ} (bg : ∀ᵐ t, ‖g t‖ ≤ C) :
    (∀ z : ℂ, |z.re| < π → Integrable (fun t : ℝ =>
      (exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ))) • g t)) ∧
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ t : ℝ,
      (exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ))) • g t) {z | |z.re| < π} := by
  have hm (z : ℂ) := (continuous_weightedSech z).aestronglyMeasurable (μ := volume) |>.smul hg
  have hdom (z : ℂ) (hz : |z.re| < π) :
      ∃ u ∈ 𝓝 z, ∃ B : ℝ → ℝ, Integrable B ∧
        ∀ᵐ t, ∀ x ∈ u, ‖weightedSech x t • g t‖ ≤ B t := by
    obtain ⟨r, hzr, hr⟩ := exists_between hz
    have hr₀ := (abs_nonneg _).trans hzr.le
    obtain ⟨B, hi, hB⟩ :=
      exists_integrable_bound_weightedSech (r := r) (by rwa [abs_of_nonneg hr₀])
    have hn : {x : ℂ | |x.re| < r} ∈ 𝓝 z :=
      (isOpen_lt continuous_re.abs continuous_const).mem_nhds hzr
    refine ⟨_, hn, _, hi.mul_const C, ?_⟩
    filter_upwards [bg] with t ht x hx
    rw [norm_smul]
    have h := hB t x (le_of_lt hx)
    exact mul_le_mul h ht (norm_nonneg _) ((norm_nonneg _).trans h)
  constructor
  · intro z hz
    obtain ⟨u, hu, B, hi, hB⟩ := hdom z hz
    exact hi.mono' (hm z) (hB.mono fun t ht => ht z (mem_of_mem_nhds hu))
  · exact TauCeti.analyticOnNhd_integral_of_dominated
      (isOpen_lt continuous_re.abs continuous_const) (fun z _ => hm z) hdom
      (ae_of_all _ fun t => by fun_prop)

private theorem fourier_weightedSech_zero (g : ℝ → E) (w : ℝ) :
    𝓕 (fun t => weightedSech 0 t • g t) w = ∫ t, weightedSech (2 * π * w * I) t • g t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [weightedSech, smul_smul, neg_zero, zero_mul, exp_zero,
    ← mul_div_assoc, mul_one]
  congr 3
  push_cast
  ring

/-- Two bounded continuous functions into a complex Banach space are equal if
their weighted integrals agree on a set of real parameters with a limit point in `(-π, π)`. -/
public theorem Continuous.eq_of_frequently_weightedSech_integral_eq [CompleteSpace E]
    (hg : Continuous g) (hh : Continuous h)
    {C D : ℝ} (bg : ∀ t, ‖g t‖ ≤ C) (bh : ∀ t, ‖h t‖ ≤ D)
    {θ₀ : ℝ} (hθ₀ : |θ₀| < π)
    (he : ∃ᶠ θ : ℝ in 𝓝[≠] θ₀,
      (∫ t : ℝ, (exp (-(θ : ℂ) * t) / (2 * (Real.cosh (π * t) : ℂ))) • g t) =
        ∫ t : ℝ, (exp (-(θ : ℂ) * t) / (2 * (Real.cosh (π * t) : ℂ))) • h t) :
    g = h := by
  obtain ⟨ig, ag⟩ := hg.aestronglyMeasurable.integrable_and_analyticOnNhd_weightedSech
    (ae_of_all _ bg)
  obtain ⟨ih, ah⟩ := hh.aestronglyMeasurable.integrable_and_analyticOnNhd_weightedSech
    (ae_of_all _ bh)
  have hc : IsPreconnected {z : ℂ | |z.re| < π} := by
    simp_rw [abs_lt]
    exact ((convex_Ioo (-π) π).linear_preimage reLm).isPreconnected
  have heq := ag.differentiableOn.eqOn_of_frequently_ofReal_eq ah.differentiableOn
    (isOpen_lt continuous_re.abs continuous_const) hc (t₀ := θ₀) hθ₀ he
  -- At imaginary parameters the identity gives equal Fourier transforms.
  have h0 : |(0 : ℂ).re| < π := by simp [Real.pi_pos]
  have hae : (fun t => weightedSech 0 t • g t) =ᵐ[volume] fun t => weightedSech 0 t • h t := by
    refine (ig 0 h0).ae_eq_of_fourier_eq (ih 0 h0) (funext fun w => ?_)
    refine (fourier_weightedSech_zero g w).trans (Eq.trans ?_ (fourier_weightedSech_zero h w).symm)
    exact heq (show 2 * (π : ℂ) * w * I ∈ {z : ℂ | |z.re| < π} by simp [Real.pi_pos])
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hg hh
  filter_upwards [hae] with t ht
  have hn : weightedSech 0 t ≠ 0 := div_ne_zero (exp_ne_zero _) (weightedSech_den_ne t)
  exact (smul_right_inj hn).mp ht
