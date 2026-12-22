/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.LaplaceTransform.TruncatedInversion

/-!
# Two-sided Laplace inversion at a Dini point

If `u ↦ e^{-cu} g(u)` is integrable and `g` satisfies Dini's condition at `u₀`, the symmetric
vertical truncations of the inverse two-sided Laplace integral of `g` on the line `Re s = c`
converge to `g(u₀)`. By `TauCeti.intervalIntegral_bilateralLaplace_eq_fourier` the truncations are
`e^{cu₀}` times truncated Fourier inversion of `h(u) = e^{-cu} g(u)` at `u₀`, so the Dini criterion
for Fourier inversion, `MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier`,
applies once Dini's condition is transferred from `g` to `h`: the two quotients differ by the
continuous function `g(u₀)(e^{-c(u₀-v)} - e^{-cu₀})/v`. Neither continuity at `u₀` nor
integrability of the transform on the line is assumed.

## Main results

* `TauCeti.tendsto_truncated_laplaceInv_of_dini`: two-sided Laplace inversion at a Dini point.

## References

Adapted from Robby Sneiderman's bilateral Laplace inversion in the Prime Number Theorem and more
project, `PrimeNumberTheoremAnd/LaplaceInversion.lean`
(<https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>, revision `19a7a38`).
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped FourierTransform Topology

namespace TauCeti

/-- Dini's condition at `u₀` for `g` gives Dini's condition at `u₀`, in the form of the Fourier
Dini criterion, for the exponentially weighted function `u ↦ e^{-cu} g(u)`. -/
private theorem intervalIntegrable_inv_smul_exp_mul_sub {g : ℝ → ℂ} (c : ℝ) {u₀ δ : ℝ}
    (hdini : IntervalIntegrable (fun v : ℝ ↦ (g (u₀ - v) - g u₀) / (v : ℂ)) volume (-δ) δ) :
    IntervalIntegrable (fun v : ℝ ↦ (v : ℂ)⁻¹ •
      (Real.exp (-c * (u₀ - v)) • g (u₀ - v) - Real.exp (-c * u₀) • g u₀))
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
    smul_eq_mul, Complex.real_smul]
  push_cast
  field_simp
  ring

/-- **Two-sided Laplace inversion at a Dini point.** Let `g : ℝ → ℂ` and `c ∈ ℝ` with
`u ↦ e^{-cu} g(u)` integrable, and suppose that `v ↦ (g(u₀ - v) - g(u₀))/v` is integrable on
`[-δ, δ]` for some `δ ≠ 0`. Then the inverse two-sided Laplace integral truncated at height `T`
tends to `g(u₀)`: `(2π)⁻¹ ∫_{-T}^{T} G(c + iy) e^{(c+iy)u₀} dy → g(u₀)` as `T → ∞`, where
`G(s) = ∫ g(u) e^{-su} du`. Neither continuity at `u₀` nor integrability of `G` on the line is
assumed. -/
theorem tendsto_truncated_laplaceInv_of_dini {g : ℝ → ℂ} {c : ℝ}
    (hg : Integrable fun u : ℝ ↦ (Real.exp (-c * u) : ℂ) * g u) {u₀ δ : ℝ} (hδ : δ ≠ 0)
    (hdini : IntervalIntegrable (fun v : ℝ ↦ (g (u₀ - v) - g u₀) / (v : ℂ)) volume (-δ) δ) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) *
        ∫ y in -T..T, (∫ u : ℝ, cexp (-(((c : ℂ) + y * I) * u)) * g u) *
          cexp (((c : ℂ) + y * I) * u₀))
      atTop (𝓝 (g u₀)) := by
  have hh : Integrable fun u : ℝ ↦ Real.exp (-c * u) • g u := by
    simpa only [Complex.real_smul] using hg
  -- Fourier inversion of `u ↦ e^{-cu} g(u)` at `u₀`, along the heights `T / 2π`
  have hF := ((hh.tendsto_intervalIntegral_fourierInv_fourier (x := u₀) hδ
    (intervalIntegrable_inv_smul_exp_mul_sub c hdini)).comp
    (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * π))).const_smul
      (Real.exp (c * u₀))
  rw [smul_smul, ← Real.exp_add, show c * u₀ + -c * u₀ = 0 by ring, Real.exp_zero,
    one_smul] at hF
  refine hF.congr fun T ↦ ?_
  simp only [Function.comp_apply, id]
  rw [← intervalIntegral_bilateralLaplace_eq_fourier, Complex.real_smul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [smul_eq_mul, neg_mul]
  rw [mul_comm]

end TauCeti
