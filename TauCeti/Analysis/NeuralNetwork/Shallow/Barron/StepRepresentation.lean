/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.NeuralNetwork.Shallow.Barron.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IntervalIntegral.Step
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FirstMoment

/-!
# Functions of finite Barron norm as superpositions of steps

Let `f` be a continuous integrable real function on a finite-dimensional real inner product space
`E` whose Fourier transform has an integrable first moment, with Barron norm `C = barronNorm f`,
and let `μ` be a finite measure carried by the closed ball of radius `r` about `0`. On that ball
`f - f 0` is a superposition of the steps `x ↦ 1[⟪u, x⟫ + t ≥ 0]`, the indicators of closed
half-spaces, of total mass at most `2 * r * C`. This file proves this in `L²(μ)`: the class of
`f - f 0` lies in the closed convex hull of the steps multiplied by constants of absolute value
`2 * r * C`.

By Fourier inversion `f x - f 0` is the integral over `ξ` of the real part of
`(𝐞 ⟪ξ, x⟫ - 1) * 𝓕 f ξ`. This is a function of `z = ⟪ξ, x⟫`, with `|z| ≤ ‖ξ‖ * r` on the ball and
derivative at most `2π ‖𝓕 f ξ‖`, hence a superposition of steps in `z` of mass at most
`2 * (‖ξ‖ * r) * (2π ‖𝓕 f ξ‖)`, whose integral over `ξ` is `2 * r * C`. The superposition is
used in its dual form: a function `h` whose integrals over all closed half-spaces are at most `S`
pairs with `f - f 0` to at most `2 * r * C * S`, and the Hahn–Banach theorem turns this into
membership in the closed convex hull.

## Main results

* `TauCeti.abs_integral_mul_sub_apply_zero_le_mul_barronNorm_mul`: the dual form, for an
  integrable function `h` and an s-finite measure `μ`.
* `TauCeti.memLp_sub_apply_zero_of_integrable_norm_mul_fourier`: `f - f 0` is in `L^p(μ)` for every
  `p`, so that it has a class in `L²(μ)`.
* `TauCeti.mem_closure_convexHull_step_of_ae_eq`: the class of `f - f 0` in `L²(μ)` lies in the
  closed convex hull of the steps multiplied by constants of absolute value `2 * r * barronNorm f`.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Theorem 3.1, p. 18.
* A. R. Barron, *Universal approximation bounds for superpositions of a sigmoidal function*,
  IEEE Trans. Inform. Theory 39 (1993), 930–945.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace TauCeti

/-- The real part of `𝐞 z * c`, as a function of the real variable `z`. -/
private noncomputable def phase (c : ℂ) (z : ℝ) : ℝ := (𝐞 z * c).re

private theorem phase_apply (c : ℂ) (z : ℝ) : phase c z = (𝐞 z * c).re := by rw [phase]

private theorem hasDerivAt_phase (c : ℂ) (z : ℝ) :
    HasDerivAt (phase c) (2 * π * Complex.I * 𝐞 z * c).re z := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_fourierChar z).mul_const c)
  simpa only [Function.comp_def, Complex.reCLM_apply, ← phase_apply] using h

private theorem abs_deriv_phase_le (c : ℂ) (z : ℝ) : |deriv (phase c) z| ≤ 2 * π * ‖c‖ := by
  rw [(hasDerivAt_phase c z).deriv]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  simp [abs_of_pos pi_pos]

private theorem continuous_deriv_phase (c : ℂ) : Continuous (deriv (phase c)) := by
  rw [funext fun z ↦ (hasDerivAt_phase c z).deriv]
  fun_prop

private theorem integral_norm_deriv_phase_le (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (-R)..R, ‖deriv (phase c) t‖ ≤ 2 * R * (2 * π * ‖c‖) := by
  refine (le_abs_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
    fun t _ ↦ (norm_norm _).trans_le (abs_deriv_phase_le c t)).trans_eq ?_)
  rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
  ring

private theorem abs_phase_le (c : ℂ) (z : ℝ) : |phase c z| ≤ ‖c‖ := by
  rw [phase_apply]
  exact (Complex.abs_re_le_norm _).trans_eq (by simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {μ : Measure E} {r : ℝ}

/-- Fourier inversion, in real form. -/
private theorem integral_phase_eq (hf : Continuous f) (hfi : Integrable f)
    (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖) (x : E) :
    ∫ ξ, phase (𝓕 (fun x => (f x : ℂ)) ξ) ⟪ξ, x⟫ = f x := by
  have hg := Real.integrable_fourier_of_integrable_norm_mul hB
  have h := congr_fun (Continuous.fourierInv_fourier_eq_of_integrable_norm_mul
    (f := fun x => (f x : ℂ)) (by fun_prop) hfi.ofReal hB) x
  rw [fourierInv_eq] at h
  have hre := integral_re (hg.fourierChar_smul (φ := fun ξ ↦ ⟪ξ, x⟫) (by fun_prop))
  rw [h] at hre
  simpa [phase_apply, Circle.smul_def] using hre

/-- **The step representation, in dual form.** Let `f` be a continuous integrable real function
whose Fourier transform has an integrable first moment, and let `μ` be an s-finite measure carried
by the closed ball of radius `r` about `0`. If the integrals of an integrable function `h` over all
closed half-spaces `{x | 0 ≤ ⟪u, x⟫ + t}` are at most `S` in absolute value, then
`|∫ x, h x * (f x - f 0) ∂μ| ≤ 2 * r * barronNorm f * S`. -/
theorem abs_integral_mul_sub_apply_zero_le_mul_barronNorm_mul [SFinite μ] (hf : Continuous f)
    (hfi : Integrable f) (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖) (hr : 0 ≤ r)
    (hμ : μ (Metric.closedBall 0 r)ᶜ = 0) {h : E → ℝ} (hh : Integrable h μ) {S : ℝ}
    (hS : ∀ (u : E) (t : ℝ), |∫ x in {x | 0 ≤ ⟪u, x⟫ + t}, h x ∂μ| ≤ S) :
    |∫ x, h x * (f x - f 0) ∂μ| ≤ 2 * r * barronNorm f * S := by
  set g := 𝓕 (fun x => (f x : ℂ))
  have hg : Integrable g := Real.integrable_fourier_of_integrable_norm_mul hB
  have hgc : Continuous g := hfi.ofReal.continuous_fourier
  have hphase (x : E) : Integrable fun ξ ↦ phase (g ξ) ⟪ξ, x⟫ :=
    (hg.fourierChar_smul (φ := fun ξ ↦ ⟪ξ, x⟫) (by fun_prop)).re
  have hsub (x : E) : f x - f 0 = ∫ ξ, (phase (g ξ) ⟪ξ, x⟫ - phase (g ξ) 0) := by
    have h0 := hphase 0
    simp only [inner_zero_right] at h0
    rw [integral_sub (hphase x) h0, integral_phase_eq hf hfi hB]
    simpa using (integral_phase_eq hf hfi hB 0).symm
  -- The pairing is an iterated integral, and the order of integration can be exchanged.
  have hprod : Integrable (Function.uncurry fun x ξ ↦
      h x * (phase (g ξ) ⟪ξ, x⟫ - phase (g ξ) 0)) (μ.prod volume) := by
    refine ((hh.norm.mul_prod (hg.norm.const_mul 2))).mono' ?_ (.of_forall fun p ↦ ?_)
    · refine hh.aestronglyMeasurable.comp_fst.mul (Continuous.aestronglyMeasurable ?_)
      simp only [phase_apply]
      fun_prop
    · rw [Function.uncurry, norm_mul, two_mul]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (abs_phase_le _ _) (abs_phase_le _ _))
  have hswap : ∫ x, h x * (f x - f 0) ∂μ =
      ∫ ξ, ∫ x, h x * (phase (g ξ) ⟪ξ, x⟫ - phase (g ξ) 0) ∂μ := by
    rw [← integral_integral_swap hprod]
    simp_rw [integral_const_mul, ← hsub]
  -- For each frequency the inner integral is bounded by the one-variable step representation.
  have hξ (ξ : E) : ‖∫ x, h x * (phase (g ξ) ⟪ξ, x⟫ - phase (g ξ) 0) ∂μ‖ ≤
      2 * r * S * (2 * π * ‖ξ‖ * ‖g ξ‖) := by
    have hball : ∀ᵐ x ∂μ, |⟪ξ, x⟫| ≤ ‖ξ‖ * r := by
      filter_upwards [compl_mem_ae_iff.2 hμ] with x hx
      rw [compl_compl, mem_closedBall_zero_iff] at hx
      exact (abs_real_inner_le_norm ξ x).trans (by gcongr)
    refine (norm_integral_smul_comp_sub_apply_zero_le hh (by fun_prop) (by positivity) hball
      (HasDerivAt.continuousOn fun t _ ↦ hasDerivAt_phase _ t)
      (fun t _ ↦ (hasDerivAt_phase _ t).differentiableAt.hasDerivAt)
      ((continuous_deriv_phase _).intervalIntegrable _ _) (S := S)
      (fun t _ ↦ ?_) (fun t _ ↦ ?_)).trans ?_
    · simpa [← sub_eq_add_neg] using hS ξ (-t)
    · simpa [neg_add_eq_sub] using hS (-ξ) t
    · exact (mul_le_mul_of_nonneg_right (integral_norm_deriv_phase_le _ (by positivity))
        ((abs_nonneg _).trans (hS 0 0))).trans_eq (by ring)
  rw [hswap, barronNorm_def]
  refine (norm_integral_le_of_norm_le ((hB.const_mul (2 * π)).const_mul (2 * r * S))
    (.of_forall fun ξ ↦ (hξ ξ).trans_eq (by ring))).trans_eq ?_
  simp_rw [mul_assoc, integral_const_mul]
  ring

/-- Let `f` be a continuous integrable real function whose Fourier transform has an integrable first
moment, and let `μ` be a finite measure carried by a closed ball about `0`. Then `f - f 0` is
bounded on the ball, so it is in `L^p(μ)` for every `p`. -/
theorem memLp_sub_apply_zero_of_integrable_norm_mul_fourier [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (hf : Continuous f) (hfi : Integrable f)
    (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖)
    (hμ : μ (Metric.closedBall 0 r)ᶜ = 0) : MemLp (fun x ↦ f x - f 0) p μ := by
  refine .of_bound (by fun_prop) (r * barronNorm f) ?_
  filter_upwards [compl_mem_ae_iff.2 hμ] with x hx
  rw [compl_compl, mem_closedBall_zero_iff] at hx
  exact (abs_sub_apply_zero_le_norm_mul_barronNorm hf hfi hB x).trans
    (mul_le_mul_of_nonneg_right hx (barronNorm_nonneg f))

/-- **The step representation of a function of finite Barron norm.** Let `f` be a continuous
integrable real function whose Fourier transform has an integrable first moment, and let `μ` be a
finite measure carried by the closed ball of radius `r` about `0`. The class of `x ↦ f x - f 0` in
`L²(μ)` lies in the closed convex hull of the steps `x ↦ 1[⟪u, x⟫ + t ≥ 0]` multiplied by constants
of absolute value `2 * r * barronNorm f`. -/
theorem mem_closure_convexHull_step_of_ae_eq [IsFiniteMeasure μ] (hf : Continuous f)
    (hfi : Integrable f) (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖) (hr : 0 ≤ r)
    (hμ : μ (Metric.closedBall 0 r)ᶜ = 0) {F : Lp ℝ 2 μ} (hF : F =ᵐ[μ] fun x ↦ f x - f 0) :
    F ∈ closure (convexHull ℝ {G : Lp ℝ 2 μ | ∃ (c : ℝ) (u : E) (t : ℝ),
      |c| = 2 * r * barronNorm f ∧
        G =ᵐ[μ] fun x ↦ c * (Ici (0 : ℝ)).indicator 1 (⟪u, x⟫ + t)}) := by
  set b := 2 * r * barronNorm f with hbdef
  have hb : 0 ≤ b := mul_nonneg (by positivity) (barronNorm_nonneg f)
  by_contra hFmem
  obtain ⟨l, s, hl, hsF⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _).closure isClosed_closure hFmem
  -- Represent the separating functional by a function `h` in `L²(μ)`.
  set h : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm l with hhdef
  have hlh (G : Lp ℝ 2 μ) : l G = ∫ x, h x * G x ∂μ := by
    rw [← InnerProductSpace.toDual_symm_apply, L2.inner_def]
    simp [hhdef, mul_comm]
  have hh : Integrable h μ := (Lp.memLp h).integrable one_le_two
  -- The functional is less than `s` at each step multiplied by `± b`.
  have hstep (c : ℝ) (hc : |c| = b) (u : E) (t : ℝ) :
      c * ∫ x in {x | 0 ≤ ⟪u, x⟫ + t}, h x ∂μ < s := by
    have hmeas : MeasurableSet {x | 0 ≤ ⟪u, x⟫ + t} :=
      measurableSet_le measurable_const (by fun_prop)
    have hmem : MemLp (fun x ↦ c * (Ici (0 : ℝ)).indicator 1 (⟪u, x⟫ + t)) 2 μ :=
      (MemLp.of_bound (((measurable_one.indicator measurableSet_Ici).comp
        (by fun_prop : Measurable fun x ↦ ⟪u, x⟫ + t)).aestronglyMeasurable) 1
        (.of_forall fun _ ↦ (norm_indicator_le_norm_self _ _).trans (by simp))).const_mul c
    have hlt := hl _ (subset_closure (subset_convexHull ℝ _ ⟨c, u, t, hc, hmem.coeFn_toLp⟩))
    rw [hlh, integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ congrArg (h x * ·) hx)] at hlt
    rw [← integral_indicator hmeas, ← integral_const_mul]
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans_lt hlt
    by_cases hx : 0 ≤ ⟪u, x⟫ + t <;> simp [hx, mul_comm]
  have hlF : l F = ∫ x, h x * (f x - f 0) ∂μ := by
    rw [hlh]
    exact integral_congr_ae (hF.mono fun x hx ↦ congrArg (h x * ·) hx)
  rcases hb.eq_or_lt with hb0 | hb0
  · -- If `b = 0`, the dual form gives `l F = 0`, and `0 < s` since `0` is one of the steps.
    have hdual := abs_integral_mul_sub_apply_zero_le_mul_barronNorm_mul hf hfi hB hr hμ hh
      (S := ∫ x, |h x| ∂μ) fun u t ↦ (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hh.norm (.of_forall fun x ↦ norm_nonneg _))
    rw [← hbdef, ← hb0, zero_mul, ← hlF] at hdual
    have h₀ := hstep 0 (by rw [abs_zero, hb0]) 0 0
    rw [zero_mul] at h₀
    linarith [le_abs_self (l F)]
  · -- Otherwise the half-space integrals of `h` are at most `s / b`, and it gives `l F ≤ s`.
    have hdual := abs_integral_mul_sub_apply_zero_le_mul_barronNorm_mul hf hfi hB hr hμ hh
      (S := s / b) fun u t ↦ by
        have h₁ := hstep b (abs_of_pos hb0) u t
        have h₂ := hstep (-b) (by rw [abs_neg, abs_of_pos hb0]) u t
        rw [le_div_iff₀' hb0]
        rcases abs_cases (∫ x in {x | 0 ≤ ⟪u, x⟫ + t}, h x ∂μ) with ⟨h, -⟩ | ⟨h, -⟩ <;>
          rw [h] <;> linarith
    rw [← hbdef, mul_div_cancel₀ _ hb0.ne', ← hlF] at hdual
    linarith [le_abs_self (l F)]

end TauCeti
