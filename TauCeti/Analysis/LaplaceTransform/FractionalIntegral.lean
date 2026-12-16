/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# The Laplace transform of a fractional integral

Let `α > 0` and let `I^α f(t) = Γ(α)⁻¹ ∫₀^t (t - u)^(α - 1) f(u) du` be the Riemann–Liouville
fractional integral `TauCeti.fractionalIntegral` of a function with values in a complex normed
space. If `e^(-s t) f(t)` is integrable on `(0, ∞)` for some `s` with `0 < Re s`, then so is
`e^(-s t) I^α f(t)`, and `𝓛[I^α f](s) = s^(-α) 𝓛[f](s)` with the principal branch of the power.

The half-plane is needed: for `f` the indicator of `(0, 1)` the transform of `f` converges
absolutely at every `s`, but `I^1 f = 1` on `(1, ∞)`, so `e^(-s t) I^1 f(t)` is not integrable
for `Re s ≤ 0`.

## Main results

* `TauCeti.hasLaplace_fractionalIntegral`: if `HasLaplace f s F`, `0 < α` and `0 < Re s`, then
  `HasLaplace (I^α f) s (s^(-α) • F)`.

## Implementation notes

`I^α f` is the convolution on `(0, ∞)` of `f` with `t^(α - 1) / Γ(α)`, whose Laplace transform is
`s^(-α)`. Multiplication by `e^(-s t)` distributes over the convolution, so the statement follows
from Mathlib's integrability and integral of a convolution on the half-line
(`MeasureTheory.integrable_posConvolution`, `MeasureTheory.integral_posConvolution`).

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, 2010, Theorem 7.1, p. 134 (for real `s`).
* E. K. Lenzi, L. R. Evangelista, *Fractional Diffusion Equations and Anomalous Diffusion*,
  Cambridge University Press, 2018, (2.28), p. 63.
* The statement is the case of real order and base point `0` of
  `integrableOn_exp_mul_riemannLiouvilleIntegral` and `integral_exp_mul_riemannLiouvilleIntegral`
  in B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>),
  `SFIT/FractionalIntegral/LaplaceMellin.lean`; the proof here goes through Mathlib's half-line
  convolution instead.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For `t ≥ 0`, `e^(-s t) I^α f(t)` is `Γ(α)⁻¹` times the half-line convolution at `t` of
`u ↦ e^(-s u) f(u)` with `v ↦ v^(α - 1) e^(-s v)`. -/
private theorem cexp_smul_fractionalIntegral_eq (α : ℝ) (f : ℝ → E) (s : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Complex.exp (-s * t) • fractionalIntegral α f t =
      (Real.Gamma α)⁻¹ • ∫ u in (0 : ℝ)..t, (ContinuousLinearMap.lsmul ℝ ℂ).flip
        (Complex.exp (-s * u) • f u)
        (((t - u : ℝ) : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-(s * (t - u : ℝ)))) := by
  rw [fractionalIntegral_def, smul_comm, ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le ht] at hu
  have hexp : Complex.exp (-(s * (t - u : ℝ))) * Complex.exp (-s * u) = Complex.exp (-s * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpow : ((t - u : ℝ) : ℂ) ^ ((α : ℂ) - 1) = (((t - u) ^ (α - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (sub_nonneg.2 hu.2), Complex.ofReal_sub α, Complex.ofReal_one]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  rw [smul_smul, mul_assoc, hexp, hpow, mul_smul, Complex.coe_smul, smul_comm]

/-- **Laplace transform of a fractional integral**: let `0 < α` and `0 < Re s`. If `f` has the
absolutely convergent Laplace transform `F` at `s`, then the Riemann–Liouville fractional integral
`I^α f` has the absolutely convergent Laplace transform `s^(-α) F` at `s`, with the principal
branch of the power. -/
theorem hasLaplace_fractionalIntegral {α : ℝ} (hα : 0 < α) {f : ℝ → E} {s : ℂ} (hs : 0 < s.re)
    {F : E} (hF : HasLaplace f s F) :
    HasLaplace (fractionalIntegral α f) s (s ^ (-(α : ℂ)) • F) := by
  have hα' : 0 < (α : ℂ).re := by rwa [Complex.ofReal_re]
  have hg := Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi hα' hs
  have hcongr : EqOn (fun t : ℝ ↦ Complex.exp (-s * t) • fractionalIntegral α f t) (fun t ↦
      (Real.Gamma α)⁻¹ • ∫ u in (0 : ℝ)..t, (ContinuousLinearMap.lsmul ℝ ℂ).flip
        (Complex.exp (-s * u) • f u)
        (((t - u : ℝ) : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-(s * (t - u : ℝ))))) (Ioi 0) :=
    fun t ht ↦ cexp_smul_fractionalIntegral_eq α f s (le_of_lt ht)
  refine .intro ?_ ?_
  · refine IntegrableOn.congr_fun (Integrable.smul _ ?_) hcongr.symm measurableSet_Ioi
    exact (integrable_indicator_iff measurableSet_Ioi).1
      (integrable_posConvolution hF.integrableOn hg (ContinuousLinearMap.lsmul ℝ ℂ).flip)
  · by_cases hE : CompleteSpace E
    · have hΓ : (Real.Gamma α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hα).ne'
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_smul,
        integral_posConvolution hF.integrableOn hg, hF.integral_eq,
        Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα' hs,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, ← Complex.coe_smul,
        smul_smul, Complex.ofReal_inv, Complex.Gamma_ofReal, inv_mul_cancel_left₀ hΓ]
    · -- in an incomplete space every Bochner integral is `0`
      rw [← hF.integral_eq, integral_of_not_completeSpace hE, integral_of_not_completeSpace hE,
        smul_zero]

end TauCeti
