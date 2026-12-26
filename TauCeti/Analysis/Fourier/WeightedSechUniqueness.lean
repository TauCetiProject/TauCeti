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

The integrals with kernel `exp (-z t) / (2 cosh (π t))` determine an essentially
bounded, a.e. strongly measurable function into a complex Banach space up to a.e.
equality. A set of real parameters with a limit point in `(-π, π)` suffices.
For continuous inputs this gives pointwise equality, which recovers individual
matrix coefficients in the modular commutation argument.

The weighted integrals depend analytically on `z` for `|Re z| < π`. On the imaginary
axis they give the Fourier transform of the function multiplied by the kernel at zero.

The argument follows M. A. Rieffel and A. van Daele, *A bounded operator approach to
Tomita–Takesaki theory*, Pacific J. Math. 69 (1977), Lemma 4.8.
-/

-- The Fourier argument adapts Bora Basa's earlier Lean proof `coshFourierUniqueness`.

open MeasureTheory Set Filter
open scoped Real Topology FourierTransform

namespace Complex

private noncomputable def weightedSech (z : ℂ) (t : ℝ) : ℂ :=
  exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ))

private theorem weightedSech_apply (z : ℂ) (t : ℝ) :
    weightedSech z t = exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ)) := rfl

private theorem weightedSech_den_ne (t : ℝ) : 2 * (Real.cosh (π * t) : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

private theorem weightedSech_ne_zero (z : ℂ) (t : ℝ) : weightedSech z t ≠ 0 := by
  rw [weightedSech_apply]
  exact div_ne_zero (exp_ne_zero _) (weightedSech_den_ne t)

private theorem continuous_weightedSech (z : ℂ) : Continuous (weightedSech z) := by
  unfold weightedSech
  exact Continuous.div (by fun_prop) (by fun_prop) weightedSech_den_ne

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
    simp only [weightedSech_apply, ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat, ofReal_neg,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show 2 * (-s / (2 * (π : ℂ))) * (π * t) = -(s : ℂ) * t by field_simp]
    ring
  refine ⟨_, (hi r hr).norm.add
    (hi (-r) (by rwa [abs_neg])).norm, ?_⟩
  intro t z hz
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  simp only [weightedSech_apply, Pi.add_apply, norm_div, norm_exp, re_mul_ofReal, neg_re, ofReal_re]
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

private theorem exists_integrable_bound_weightedSech_smul
    {C : ℝ} (bg : ∀ᵐ t, ‖g t‖ ≤ C) (z : ℂ) (hz : |z.re| < π) :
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
  have h := hB t x (le_of_lt (mem_ofPred.mp hx))
  exact mul_le_mul h ht (norm_nonneg _) ((norm_nonneg _).trans h)

/-- Multiplying an essentially bounded, a.e. strongly measurable function by the
weighted hyperbolic secant gives an integrable function for `|Re z| < π`. -/
public theorem MeasureTheory.AEStronglyMeasurable.integrable_exp_div_cosh_smul
    (hg : AEStronglyMeasurable g) {C : ℝ} (bg : ∀ᵐ t, ‖g t‖ ≤ C) {z : ℂ} (hz : |z.re| < π) :
    Integrable (fun t : ℝ => (exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ))) • g t) := by
  simp only [← weightedSech_apply]
  obtain ⟨u, hu, B, hi, hB⟩ := exists_integrable_bound_weightedSech_smul bg z hz
  exact hi.mono' ((continuous_weightedSech z).aestronglyMeasurable.smul hg)
    (hB.mono fun t ht => ht z (mem_of_mem_nhds hu))

/-- The weighted integral of an essentially bounded function is analytic for `|Re z| < π`.
If the function is not a.e. strongly measurable or the target is incomplete, the integral
vanishes identically by convention. -/
public theorem TauCeti.analyticOnNhd_integral_exp_div_cosh_smul
    {C : ℝ} (bg : ∀ᵐ t, ‖g t‖ ≤ C) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ t : ℝ,
      (exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ))) • g t) {z | |z.re| < π} := by
  simp only [← weightedSech_apply]
  by_cases hg : AEStronglyMeasurable g
  · refine TauCeti.analyticOnNhd_integral_of_dominated
      (isOpen_lt continuous_re.abs continuous_const)
      (fun z _ => (continuous_weightedSech z).aestronglyMeasurable.smul hg)
      (fun z hz => exists_integrable_bound_weightedSech_smul bg z (mem_ofPred.mp hz))
      (ae_of_all _ fun t => ?_)
    simp only [weightedSech_apply]
    fun_prop
  · have hzero : (fun z : ℂ => ∫ t, weightedSech z t • g t) = fun _ => 0 := by
      funext z
      refine integral_undef fun hi => hg ?_
      exact (aestronglyMeasurable_fun_smul_iff₀
        (continuous_weightedSech z).aestronglyMeasurable
        (ae_of_all _ (weightedSech_ne_zero z))).mp hi.aestronglyMeasurable
    rw [hzero]
    exact analyticOnNhd_const

private theorem fourier_weightedSech_zero (g : ℝ → E) (w : ℝ) :
    𝓕 (fun t => weightedSech 0 t • g t) w = ∫ t, weightedSech (2 * π * w * I) t • g t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [weightedSech_apply, smul_smul, neg_zero, zero_mul, exp_zero,
    ← mul_div_assoc, mul_one]
  congr 3
  push_cast
  ring

/-- Essentially bounded, a.e. strongly measurable functions into a complex Banach space
agree almost everywhere if their weighted integrals agree on a set of real parameters
with a limit point in `(-π, π)`. -/
public theorem MeasureTheory.AEStronglyMeasurable.ae_eq_of_frequently_integral_exp_div_cosh_smul_eq
    [CompleteSpace E] (hg : AEStronglyMeasurable g) (hh : AEStronglyMeasurable h)
    {C D : ℝ} (bg : ∀ᵐ t, ‖g t‖ ≤ C) (bh : ∀ᵐ t, ‖h t‖ ≤ D)
    {θ₀ : ℝ} (hθ₀ : |θ₀| < π)
    (he : ∃ᶠ θ : ℝ in 𝓝[≠] θ₀,
      (∫ t : ℝ, (exp (-(θ : ℂ) * t) / (2 * (Real.cosh (π * t) : ℂ))) • g t) =
        ∫ t : ℝ, (exp (-(θ : ℂ) * t) / (2 * (Real.cosh (π * t) : ℂ))) • h t) :
    g =ᵐ[volume] h := by
  have ag := TauCeti.analyticOnNhd_integral_exp_div_cosh_smul bg
  have ah := TauCeti.analyticOnNhd_integral_exp_div_cosh_smul bh
  have hc : IsPreconnected {z : ℂ | |z.re| < π} := by
    simp_rw [abs_lt]
    exact ((convex_Ioo (-π) π).linear_preimage reLm).isPreconnected
  have heq := ag.differentiableOn.eqOn_of_frequently_ofReal_eq ah.differentiableOn
    (isOpen_lt continuous_re.abs continuous_const) hc (t₀ := θ₀)
    (by simpa only [mem_ofPred_eq, ofReal_re] using hθ₀) he
  -- At imaginary parameters the identity gives equal Fourier transforms.
  have h0 : |(0 : ℂ).re| < π := by simp [Real.pi_pos]
  have ig := hg.integrable_exp_div_cosh_smul bg h0
  have ih := hh.integrable_exp_div_cosh_smul bh h0
  simp only [← weightedSech_apply] at ig ih heq
  have hae : (fun t => weightedSech 0 t • g t) =ᵐ[volume] fun t => weightedSech 0 t • h t := by
    refine ig.ae_eq_of_fourier_eq ih (funext fun w => ?_)
    refine (fourier_weightedSech_zero g w).trans (Eq.trans ?_ (fourier_weightedSech_zero h w).symm)
    exact heq (show 2 * (π : ℂ) * w * I ∈ {z : ℂ | |z.re| < π} by simp [Real.pi_pos])
  filter_upwards [hae] with t ht
  exact (smul_right_inj (weightedSech_ne_zero 0 t)).mp ht

/-- Two bounded continuous functions into a complex Banach space are equal if
their weighted integrals agree on a set of real parameters with a limit point in `(-π, π)`. -/
public theorem Continuous.eq_of_frequently_integral_exp_div_cosh_smul_eq [CompleteSpace E]
    (hg : Continuous g) (hh : Continuous h)
    {C D : ℝ} (bg : ∀ t, ‖g t‖ ≤ C) (bh : ∀ t, ‖h t‖ ≤ D)
    {θ₀ : ℝ} (hθ₀ : |θ₀| < π)
    (he : ∃ᶠ θ : ℝ in 𝓝[≠] θ₀,
      (∫ t : ℝ, (exp (-(θ : ℂ) * t) / (2 * (Real.cosh (π * t) : ℂ))) • g t) =
        ∫ t : ℝ, (exp (-(θ : ℂ) * t) / (2 * (Real.cosh (π * t) : ℂ))) • h t) :
    g = h :=
  Measure.eq_of_ae_eq (hg.aestronglyMeasurable.ae_eq_of_frequently_integral_exp_div_cosh_smul_eq
    hh.aestronglyMeasurable (ae_of_all _ bg) (ae_of_all _ bh) hθ₀ he) hg hh
