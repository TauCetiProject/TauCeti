/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Uniqueness from weighted hyperbolic secant integrals

The averages with kernel `exp (-z t) / (2 cosh (π t))` determine a bounded continuous
function with values in a complex Banach space. In the modular commutation argument
this recovers individual matrix coefficients from their averages. Real parameters
accumulating at zero suffice. On the imaginary axis the analytic continuation gives
the Fourier transform of the function multiplied by the kernel at zero.

The argument follows M. A. Rieffel and A. van Daele, *A bounded operator approach to
Tomita–Takesaki theory*, Pacific J. Math. 69 (1977), Lemma 4.8. The estimates and
Fourier argument adapt Bora Basa's earlier Lean proof `coshFourierUniqueness`.
-/

open MeasureTheory Set Filter
open scoped Real Topology FourierTransform

namespace Complex

private noncomputable def weightedSech (z : ℂ) (t : ℝ) : ℂ :=
  exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ))

private theorem weightedSech_den_ne (t : ℝ) : 2 * (Real.cosh (π * t) : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

private theorem continuous_weightedSech (z : ℂ) : Continuous (weightedSech z) :=
  Continuous.div (by fun_prop) (by fun_prop) weightedSech_den_ne

private theorem norm_weightedSech_le {z : ℂ} {r : ℝ} (hz : |z.re| ≤ r) (t : ℝ) :
    ‖weightedSech z t‖ ≤ Real.exp (-((π - r) * |t|)) := by
  have hd : Real.exp (π * |t|) ≤ 2 * Real.cosh (π * t) := by
    have h := Real.exp_le_two_mul_cosh |π * t|
    rwa [Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos] at h
  have he : (-z * t).re ≤ r * |t| := by
    rw [re_mul_ofReal, neg_re]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg t)
  simp only [weightedSech, norm_div, norm_exp, norm_mul, norm_ofNat, norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  refine (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he) (Real.exp_pos _) hd).trans_eq ?_
  rw [← Real.exp_sub, ← sub_mul, ← neg_mul, neg_sub]

/-- The exponentially weighted hyperbolic secant kernel is integrable throughout
the open strip `|Re z| < π`. -/
public theorem integrable_weightedSech (z : ℂ) (hz : |z.re| < π) :
    Integrable (fun t : ℝ => exp (-z * t) / (2 * (Real.cosh (π * t) : ℂ))) :=
  (TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr hz)).mono'
    (continuous_weightedSech z).aestronglyMeasurable (ae_of_all _ (norm_weightedSech_le le_rfl))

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
  refine ⟨fun z hz => (z.integrable_weightedSech hz).smul_bdd C hg bg, ?_⟩
  refine TauCeti.analyticOnNhd_integral_of_dominated
    (isOpen_lt continuous_re.abs continuous_const)
    (fun z _ => (continuous_weightedSech z).aestronglyMeasurable.smul hg) ?_ ?_
  · intro z hz
    obtain ⟨r, hzr, hr⟩ := exists_between (mem_ofPred.mp hz)
    have hn : {x : ℂ | |x.re| < r} ∈ 𝓝 z :=
      (isOpen_lt continuous_re.abs continuous_const).mem_nhds hzr
    refine ⟨_, hn, _, (TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr hr)).mul_const C, ?_⟩
    filter_upwards [bg] with t ht x hx
    rw [norm_smul]
    exact mul_le_mul (norm_weightedSech_le (le_of_lt hx) t) ht (norm_nonneg _) (Real.exp_pos _).le
  · exact ae_of_all _ fun t => by fun_prop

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
their weighted integrals agree at nonzero real parameters accumulating at zero. -/
public theorem Continuous.eq_of_frequently_weightedSech_integral_eq [CompleteSpace E]
    (hg : Continuous g) (hh : Continuous h)
    {C D : ℝ} (bg : ∀ t, ‖g t‖ ≤ C) (bh : ∀ t, ‖h t‖ ≤ D)
    (he : ∃ᶠ θ : ℝ in 𝓝[≠] 0,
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
    (isOpen_lt continuous_re.abs continuous_const) hc (t₀ := 0) (by simp [Real.pi_pos]) he
  -- At imaginary parameters the identity gives equal Fourier transforms.
  have h0 : |(0 : ℂ).re| < π := by simp [Real.pi_pos]
  have hF : 𝓕 (weightedSech 0 • g - weightedSech 0 • h) = 0 := by
    refine (Integrable.fourier_sub (ig 0 h0) (ih 0 h0)).trans (sub_eq_zero.mpr ?_)
    funext w
    refine (fourier_weightedSech_zero g w).trans (Eq.trans ?_ (fourier_weightedSech_zero h w).symm)
    exact heq (show 2 * (π : ℂ) * w * I ∈ {z : ℂ | |z.re| < π} by simp [Real.pi_pos])
  have hw := continuous_weightedSech 0
  have hd := ((hw.smul hg).sub (hw.smul hh)).eq_zero_of_fourier_eq_zero
    ((ig 0 h0).sub (ih 0 h0)) hF
  funext t
  have hn : weightedSech 0 t ≠ 0 := div_ne_zero (exp_ne_zero _) (weightedSech_den_ne t)
  exact (smul_right_inj hn).mp (congrFun (sub_eq_zero.mp hd) t)
