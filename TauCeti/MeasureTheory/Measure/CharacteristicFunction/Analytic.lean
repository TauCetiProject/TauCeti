/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Exponential moments from an analytic characteristic function

Suppose the characteristic function of a finite measure on the real line agrees near zero
with a function holomorphic on a disc about zero. Then the measure has absolute exponential
moments at every rate below the radius, and the Fourier integral represents the function
throughout the disc. In particular, agreement near zero with an entire function determines
the complex moment-generating function everywhere.

The absolute values of the even Taylor terms are the integrals of the corresponding
terms in the series for `cosh`. We use `ContDiffAt.memLp_id_of_charFun` to justify the
moment formula and
`TauCeti.lintegral_ofReal_cosh_mul_eq_tsum` for the termwise integration.

See W. Bryc, *The Normal Distribution: Characterizations with Applications*,
Theorem 2.3.5 and Corollary 2.3.6.
-/

public section

open Complex Filter MeasureTheory Metric ProbabilityTheory
open scoped Topology
open TauCeti

namespace DifferentiableOn

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} {f : ℂ → ℂ}

private theorem integrable_cosh_mul_of_charFun_eventuallyEq
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hφ : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ f t) {a : ℝ} (ha : |a| < R) :
    Integrable (fun x ↦ Real.cosh (a * x)) μ := by
  have h0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
    simpa using (abs_nonneg a).trans_lt ha
  have hm (k : ℕ) : MemLp id (2 * k : ℕ) μ := by
    apply ContDiffAt.memLp_id_of_charFun
    have hd := (hf.contDiffOn (n := (2 * k : ℕ)) isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds h0)
    exact ((hd.restrict_scalars ℝ).comp 0 ofRealCLM.contDiff.contDiffAt).congr_of_eventuallyEq hφ
  -- Extract the even terms of the absolutely summable Taylor series at a.
  have ha' : (a : ℂ) ∈ ball (0 : ℂ) R := by simpa using ha
  have hs := (summable_norm_iff.mpr (hasSum_taylorSeries_on_ball hf ha').summable).comp_injective
    (mul_right_injective₀ (two_ne_zero' ℕ))
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (Real.cosh_pos _).le),
    lintegral_ofReal_cosh_mul_eq_tsum]
  refine lt_of_eq_of_lt (tsum_congr fun k ↦ ?_) hs.tsum_ofReal_lt_top
  have hi : Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ := by
    simpa [Real.norm_eq_abs, (even_two_mul k).pow_abs] using (hm k).integrable_norm_pow'
  have hn (x : ℝ) := (even_two_mul k).pow_nonneg x
  -- The phase I ^ (2 * k) disappears in the norm, leaving the nonnegative moment.
  have hd := (hφ.iteratedDeriv_eq (2 * k)).trans (hf.iteratedDeriv_comp_ofReal isOpen_ball _ h0)
  rw [ofReal_zero, iteratedDeriv_charFun_zero (hm k)] at hd
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ← ENNReal.ofReal_mul (div_nonneg (hn a) (Nat.cast_nonneg _))]
  simp only [Function.comp_apply, sub_zero, ← hd, norm_smul, norm_inv, Complex.norm_natCast,
    norm_pow, norm_real, Real.norm_eq_abs, (even_two_mul k).pow_abs, norm_mul, norm_I,
    one_pow, one_mul, abs_of_nonneg (integral_nonneg hn)]
  congr 1
  ring

/-- If the characteristic function agrees near zero with a function holomorphic on the disc
of radius `R`, every absolute exponential moment of rate less than `R` is finite. -/
theorem integrable_exp_mul_abs_of_charFun_eventuallyEq
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hφ : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ f t) {a : ℝ} (ha : a < R) :
    Integrable (fun x ↦ Real.exp (a * |x|)) μ := by
  rcases le_or_gt a 0 with h | h
  · exact integrable_exp_mul_of_ge a 0 h (by fun_prop) (ae_of_all _ abs_nonneg)
  have hc := hf.integrable_cosh_mul_of_charFun_eventuallyEq hφ ((abs_of_pos h).trans_lt ha)
  refine (hc.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← abs_of_pos h, ← abs_mul]
  simpa only [Real.cosh_abs, abs_of_pos h] using Real.exp_le_two_mul_cosh |a * x|

/-- A holomorphic function on the disc of radius `R` agreeing with the characteristic
function near zero equals the Fourier integral `∫ x, exp (I * z * x) ∂μ` on the whole disc. -/
theorem eqOn_complexMGF_mul_I_of_charFun_eventuallyEq
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hφ : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ f t) :
    Set.EqOn f (fun z ↦ complexMGF id μ (z * I)) (ball 0 R) := by
  have hsub : ball (0 : ℝ) R ⊆ interior (integrableExpSet id μ) := by
    refine isOpen_ball.subset_interior_iff.2 fun t ht ↦ ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    refine (hf.integrable_exp_mul_abs_of_charFun_eventuallyEq hφ ht).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, id_eq, ← abs_mul]
    exact le_abs_self _
  have hg : DifferentiableOn ℂ (fun z ↦ complexMGF id μ (z * I)) (ball 0 R) := by
    refine differentiableOn_complexMGF.comp (differentiableOn_id.mul_const I) fun z hz ↦
      hsub (mem_ball_zero_iff.mpr ?_)
    exact (abs_re_le_norm (z * I)).trans_lt (by simpa using mem_ball_zero_iff.mp hz)
  intro z hz
  have h0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by simpa using pos_of_mem_ball hz
  refine hf.eqOn_of_frequently_ofReal_eq hg isOpen_ball (convex_ball _ _).isPreconnected h0
    ?_ hz
  exact ((hφ.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by
    rw [complexMGF_id_mul_I, ht]).frequently

end DifferentiableOn
