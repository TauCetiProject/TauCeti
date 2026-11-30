/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion

import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Truncated Mellin inversion as truncated Fourier inversion

For `x > 0`, the symmetric truncation at height `T` of Mathlib's Mellin inversion integral,
`(1 / 2π) ∫_{-T}^{T} x^{-(σ + iy)} • 𝓜f(σ + iy) dy`, is `x^{-σ}` times the truncation at height
`T / 2π` of the inverse Fourier integral of `h(u) = e^{-σu} f(e^{-u})` at `u = -log x`. This is
the Mellin-to-Fourier step in the proof of pointwise convergence of truncated Mellin inversion:
any convergence theorem for truncated Fourier inversion at `-log x` transfers to the Mellin
truncations at `x`. The identity holds for every `f` and `T`, with no integrability assumption,
because Mathlib's `mellin_eq_fourier` does.

Combined with the Dini criterion for Fourier inversion,
`MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier`, this gives principal-value
inversion at a Dini point, first for the two-sided Laplace transform of `g` with `e^{-cu} g(u)`
integrable, then for the Mellin transform, which is the Laplace transform of `u ↦ f(e^{-u})`.
Dini's condition at `u₀` for `g` transfers to `e^{-cu} g(u)`, since the two quotients differ by
the continuous function `g(u₀)(e^{-c(u₀-v)} - e^{-cu₀})/v`; Dini's condition at `x₀` for `f`
gives Dini's condition for `u ↦ f(e^{-u})` at `-log x₀` under the substitution `t = x₀e^v`.
Neither continuity at the point nor integrability of the transform on the line is assumed.

## Main results

* `TauCeti.intervalIntegral_cpow_smul_mellin_eq`: the truncated Mellin inversion integral as a
  truncated inverse Fourier integral.
* `TauCeti.tendsto_truncated_laplaceInv_of_dini`: two-sided Laplace inversion at a Dini point.
* `TauCeti.tendsto_truncated_mellinInv_of_dini`: principal-value Mellin inversion at a Dini
  point.

## References

Adapted from Robby Sneiderman's bilateral Laplace inversion in the Prime Number Theorem and more
project, `PrimeNumberTheoremAnd/LaplaceInversion.lean`
(<https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>, revision `19a7a38`), which proves
the Laplace and multiplicative forms by the same reduction to Fourier inversion.
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped FourierTransform Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

/-- The truncated Mellin inversion integral of `f` on the line `Re s = σ` at `x > 0` is `x^{-σ}`
times the truncated inverse Fourier integral of `u ↦ e^{-σu} f(e^{-u})` at `-log x`, the height
being divided by `2π`. -/
theorem intervalIntegral_cpow_smul_mellin_eq (f : ℝ → E) (σ : ℝ) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    (1 / (2 * π)) • ∫ y in -T..T, (x : ℂ) ^ (-(σ + y * I)) • mellin f (σ + y * I) =
      (x : ℂ) ^ (-σ : ℂ) • ∫ t in -(T / (2 * π))..T / (2 * π),
        𝐞 (t * -Real.log x) • 𝓕 (fun u : ℝ ↦ Real.exp (-σ * u) • f (Real.exp (-u))) t := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  -- each integrand is `x^{-σ}` times the Fourier integrand evaluated at `y / 2π`
  have hint (y : ℝ) : (x : ℂ) ^ (-(σ + y * I)) • mellin f (σ + y * I) =
      (x : ℂ) ^ (-σ : ℂ) • (𝐞 (y / (2 * π) * -Real.log x) •
        𝓕 (fun u : ℝ ↦ Real.exp (-σ * u) • f (Real.exp (-u))) (y / (2 * π))) := by
    rw [mellin_eq_fourier, Circle.smul_def, fourierChar_apply, neg_add, cpow_add _ _ hx0,
      mul_smul]
    have hre : ((σ : ℂ) + y * I).re = σ := by simp
    have him : ((σ : ℂ) + y * I).im = y := by simp
    rw [hre, him]
    congr 2
    rw [cpow_def_of_ne_zero hx0, ← ofReal_log hx.le]
    congr 1
    push_cast
    field_simp
  simp_rw [hint, intervalIntegral.integral_smul]
  rw [smul_comm, one_div, intervalIntegral.inv_smul_integral_comp_div
    (f := fun t ↦ 𝐞 (t * -Real.log x) • 𝓕 (fun u : ℝ ↦ Real.exp (-σ * u) • f (Real.exp (-u))) t),
    neg_div]

/-- Dini's condition at `u₀` for `g` gives Dini's condition at `u₀`, in the form of the Fourier
Dini criterion, for the exponentially weighted function `u ↦ e^{-cu} g(u)`. -/
private theorem intervalIntegrable_inv_smul_exp_mul_sub {g : ℝ → ℂ} (c : ℝ) {u₀ δ : ℝ}
    (hdini : IntervalIntegrable (fun v : ℝ ↦ (g (u₀ - v) - g u₀) / (v : ℂ)) volume (-δ) δ) :
    IntervalIntegrable (fun v : ℝ ↦ (v : ℂ)⁻¹ •
      ((Real.exp (-c * (u₀ - v)) : ℂ) * g (u₀ - v) - (Real.exp (-c * u₀) : ℂ) * g u₀))
      volume (-δ) δ := by
  let φ : ℝ → ℝ := fun v ↦ Real.exp (-c * (u₀ - v))
  have hφ : Continuous (dslope φ 0) := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨by fun_prop, by fun_prop⟩
  -- the weighted quotient is the weighted Dini quotient plus a continuous function
  have h := (hdini.continuousOn_mul (g := fun v ↦ (φ v : ℂ)) (by fun_prop)).add
    (((continuous_ofReal.comp hφ).mul (continuous_const (y := g u₀))).intervalIntegrable
      (μ := volume) (-δ) δ)
  refine h.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv
  have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv
  simp only [Pi.mul_apply, Function.comp_apply, dslope_of_ne _ hv, slope_def_field, φ, sub_zero,
    smul_eq_mul]
  push_cast
  field_simp
  ring

/-- Under `t = x₀e^v`, Dini's condition at `x₀ > 0` for `f` gives Dini's condition at `0` for
`v ↦ f(x₀e^v)`. -/
private theorem exists_intervalIntegrable_dini_comp_mul_exp {f : ℝ → ℂ} {x₀ δ : ℝ}
    (hδ : 0 < δ) (hδx₀ : δ < x₀)
    (hdini : IntervalIntegrable (fun t : ℝ ↦ (f t - f x₀) / ((t - x₀ : ℝ) : ℂ)) volume
      (x₀ - δ) (x₀ + δ)) :
    ∃ δ' > 0, IntervalIntegrable (fun v : ℝ ↦ (f (x₀ * Real.exp v) - f x₀) / (v : ℂ))
      volume (-δ') δ' := by
  have hx₀ : 0 < x₀ := hδ.trans hδx₀
  set δ' := Real.log ((x₀ + δ) / x₀)
  have hδ' : 0 < δ' := Real.log_pos (by rw [one_lt_div hx₀]; linarith)
  have hup : x₀ * Real.exp δ' = x₀ + δ := by
    rw [Real.exp_log (by positivity)]
    field_simp
  have hlow : x₀ - δ ≤ x₀ * Real.exp (-δ') := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨δ', hδ', ?_⟩
  have hmaps : (fun v ↦ x₀ * Real.exp v) '' Icc (-δ') δ' ⊆ Icc (x₀ - δ) (x₀ + δ) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hlow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hx₀.le),
      hup ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hx₀.le⟩
  -- change of variables `t = x₀e^v`
  have hI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    (fun v _ ↦ ((Real.hasDerivAt_exp v).const_mul x₀).hasDerivWithinAt)
    (fun a _ b _ hab ↦ Real.exp_injective (mul_left_cancel₀ hx₀.ne' hab)) _).mp
    (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hdini).mono_set hmaps)
  -- the Jacobian `x₀e^v` and the factor `(x₀e^v - x₀)/v` combine to `x₀(1 - e^{-v})/v`
  let ψ : ℝ → ℝ := dslope (fun v ↦ -Real.exp (-v)) 0
  have hψ : Continuous ψ := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨by fun_prop, by fun_prop⟩
  have h := ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hI).continuousOn_smul
    hψ.continuousOn
  refine h.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv
  have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv
  have hne : ((x₀ * Real.exp v - x₀ : ℝ) : ℂ) ≠ 0 := by
    refine ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hv ?_)
    exact Real.exp_eq_one_iff v |>.mp (by simpa [hx₀.ne'] using h)
  simp only [ψ, dslope_of_ne _ hv, slope_def_field, sub_zero, Real.exp_zero,
    Real.exp_neg, abs_of_pos (mul_pos hx₀ (Real.exp_pos v)), Complex.real_smul]
  have hE : (Real.exp v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos v).ne'
  set E := Real.exp v
  push_cast at hne ⊢
  field_simp
  linear_combination (f (x₀ * E) - f x₀) * mul_inv_cancel₀ (a := (E : ℂ) * x₀ - x₀)
    (by rwa [mul_comm])

/-- **Two-sided Laplace inversion at a Dini point.** Let `g : ℝ → ℂ` and `c ∈ ℝ` with
`u ↦ e^{-cu} g(u)` integrable, and suppose that `v ↦ (g(u₀ - v) - g(u₀))/v` is integrable on
`[-δ, δ]` for some `δ > 0`. Then the inverse two-sided Laplace integral truncated at height `T`
tends to `g(u₀)`: `(2π)⁻¹ ∫_{-T}^{T} G(c + iy) e^{(c+iy)u₀} dy → g(u₀)` as `T → ∞`, where
`G(s) = ∫ g(u) e^{-su} du`. Neither continuity at `u₀` nor integrability of `G` on the line is
assumed. -/
theorem tendsto_truncated_laplaceInv_of_dini {g : ℝ → ℂ} {c : ℝ}
    (hg : Integrable fun u : ℝ ↦ (Real.exp (-c * u) : ℂ) * g u) {u₀ δ : ℝ} (hδ : 0 < δ)
    (hdini : IntervalIntegrable (fun v : ℝ ↦ (g (u₀ - v) - g u₀) / (v : ℂ)) volume (-δ) δ) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) *
        ∫ y in -T..T, (∫ u : ℝ, cexp (-(((c : ℂ) + y * I) * u)) * g u) *
          cexp (((c : ℂ) + y * I) * u₀))
      atTop (𝓝 (g u₀)) := by
  -- Fourier inversion of `u ↦ e^{-cu} g(u)` at `u₀`, along the heights `T / 2π`
  have hF := ((hg.tendsto_intervalIntegral_fourierInv_fourier (x := u₀) hδ.ne'
    (intervalIntegrable_inv_smul_exp_mul_sub c hdini)).comp
    (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * π))).const_smul (cexp (c * u₀))
  have hlim : cexp (c * u₀) • ((Real.exp (-c * u₀) : ℂ) * g u₀) = g u₀ := by
    rw [smul_eq_mul, ← mul_assoc, ofReal_exp, ← Complex.exp_add]
    push_cast
    simp
  rw [hlim] at hF
  refine hF.congr fun T ↦ ?_
  -- the truncated Laplace integral is the truncated Mellin integral of `t ↦ g(-log t)` at `e^{-u₀}`
  have hcpow (z : ℂ) : ((Real.exp (-u₀) : ℝ) : ℂ) ^ (-z) = cexp (z * u₀) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ← ofReal_log
      (Real.exp_pos _).le, Real.log_exp]
    push_cast
    ring_nf
  have key :=
    intervalIntegral_cpow_smul_mellin_eq (fun t ↦ g (-Real.log t)) c (Real.exp_pos (-u₀)) T
  simp only [hcpow, mellin_eq_integral_exp_smul, Real.log_exp, neg_neg, smul_eq_mul,
    Complex.real_smul] at key
  simp only [Function.comp_apply, id, smul_eq_mul]
  rw [← key]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [mul_comm]
  simp only [neg_mul]

/-- **Principal-value Mellin inversion at a Dini point.** Let `f : ℝ → ℂ` be Mellin convergent on
the line `Re s = σ`, and let `0 < δ < x₀` with `t ↦ (f(t) - f(x₀))/(t - x₀)` integrable on
`[x₀ - δ, x₀ + δ]`. Then the inverse Mellin integral truncated at height `T` tends to `f(x₀)`.
Neither Dini's condition nor local bounded variation implies the other. -/
theorem tendsto_truncated_mellinInv_of_dini {f : ℝ → ℂ} {σ : ℝ} (hf : MellinConvergent f σ)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hδx₀ : δ < x₀)
    (hdini : IntervalIntegrable (fun t : ℝ ↦ (f t - f x₀) / ((t - x₀ : ℝ) : ℂ)) volume
      (x₀ - δ) (x₀ + δ)) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) *
        ∫ y in -T..T, (x₀ : ℂ) ^ (-((σ : ℂ) + y * I)) * mellin f ((σ : ℂ) + y * I))
      atTop (𝓝 (f x₀)) := by
  have hx₀ : 0 < x₀ := hδ.trans hδx₀
  obtain ⟨δ', hδ', hq⟩ := exists_intervalIntegrable_dini_comp_mul_exp hδ hδx₀ hdini
  -- the Laplace form for `g(u) = f(e^{-u})` at `u₀ = -log x₀`, with `c = σ`
  have hg : Integrable fun u : ℝ ↦ (Real.exp (-σ * u) : ℂ) * f (Real.exp (-u)) := by
    simpa [ofReal_exp, smul_eq_mul] using (mellinConvergent_iff_integrable_exp_smul f σ).mp hf
  have H := tendsto_truncated_laplaceInv_of_dini hg (u₀ := -Real.log x₀) hδ' <| hq.congr
    fun v _ ↦ by rw [show -(-Real.log x₀ - v) = Real.log x₀ + v by ring, Real.exp_add, neg_neg,
      Real.exp_log hx₀]
  simp only [neg_neg, Real.exp_log hx₀] at H
  refine H.congr fun T ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [mellin_eq_integral_exp_smul, mul_comm, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx₀.ne'),
    ← ofReal_log hx₀.le]
  simp only [smul_eq_mul, neg_mul]
  push_cast
  ring_nf

end TauCeti
