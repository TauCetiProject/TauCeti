/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.Analysis.LaplaceTransform.Convolution
import TauCeti.Analysis.LaplaceTransform.Elementary

/-!
# The Laplace transform of a fractional integral

Let `α > 0` and let `I^α f(t) = Γ(α)⁻¹ ∫₀^t (t - u)^(α - 1) f(u) du` be the Riemann–Liouville
fractional integral `TauCeti.fractionalIntegral` of a function with values in a complex normed
space. If `e^(-s t) f(t)` is integrable on `(0, ∞)` for some `s` with `0 < Re s`, then so is
`e^(-s t) I^α f(t)`, and `𝓛[I^α f](s) = s^(-α) 𝓛[f](s)` with the principal branch of the power.
For `α = 1` this is the rule for integrals: `t ↦ ∫₀ᵗ f(u) du` has Laplace transform `s⁻¹ 𝓛[f](s)`.

The half-plane is needed: for `f` the indicator of `(0, 1)` the transform of `f` converges
absolutely at every `s`, but `I^1 f = 1` on `(1, ∞)`, so `e^(-s t) I^1 f(t)` is not integrable
for `Re s ≤ 0`.

## Main results

* `TauCeti.hasLaplace_fractionalIntegral`: if `HasLaplace f s F`, `0 < α` and `0 < Re s`, then
  `HasLaplace (I^α f) s (s^(-α) • F)`.
* `TauCeti.hasLaplace_intervalIntegral`: if `HasLaplace f s F` and `0 < Re s`, then
  `HasLaplace (fun t ↦ ∫ u in 0..t, f u) s (s⁻¹ • F)`.

## Implementation notes

`I^α f` is the Laplace convolution of `f` with `t^(α - 1) / Γ(α)`, whose Laplace transform is
`s^(-α)`, so the statement is a case of the convolution theorem
`TauCeti.HasLaplace.posConvolution`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, 2010, Theorem 7.1, p. 134 (for real `s`).
* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser, 2011, Corollary 1.6.5, p. 38, for the rule for integrals.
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

/-- **Laplace transform of a fractional integral**: let `0 < α` and `0 < Re s`. If `f` has the
absolutely convergent Laplace transform `F` at `s`, then the Riemann–Liouville fractional integral
`I^α f` has the absolutely convergent Laplace transform `s^(-α) F` at `s`, with the principal
branch of the power. -/
theorem hasLaplace_fractionalIntegral {α : ℝ} (hα : 0 < α) {f : ℝ → E} {s : ℂ} (hs : 0 < s.re)
    {F : E} (hF : HasLaplace f s F) :
    HasLaplace (fractionalIntegral α f) s (s ^ (-(α : ℂ)) • F) := by
  by_cases hE : CompleteSpace E
  swap
  · -- in an incomplete space every Bochner integral is `0`
    rw [fractionalIntegral_of_not_completeSpace hE, ← hF.integral_eq,
      integral_of_not_completeSpace hE, smul_zero]
    exact hasLaplace_zero s
  have hα' : 0 < (α : ℂ).re := by rwa [Complex.ofReal_re]
  have hΓ : (Real.Gamma α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hα).ne'
  -- `I^α f` is `Γ(α)⁻¹` times the Laplace convolution of `f` with `t ↦ t^(α - 1)`
  have h := (hF.posConvolution (hasLaplace_cpow_sub_one hα' hs)
    (ContinuousLinearMap.lsmul ℂ ℂ).flip).const_smul (Real.Gamma α : ℂ)⁻¹
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, Complex.Gamma_ofReal,
    smul_smul, inv_mul_cancel_left₀ hΓ] at h
  refine (hasLaplace_congr_Ioi fun t (ht : 0 < t) ↦ ?_).1 h
  rw [Pi.smul_apply, posConvolution, indicator_of_mem ht, fractionalIntegral_def,
    ← Complex.ofReal_inv, Complex.coe_smul]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le ht.le] at hu
  rw [ContinuousLinearMap.bilinearRestrictScalars_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow (sub_nonneg.2 hu.2),
    Complex.coe_smul]

/-- **Laplace transform of an integral**: if `0 < Re s` and `f` has the absolutely convergent
Laplace transform `F` at `s`, then `t ↦ ∫₀ᵗ f(u) du` has the absolutely convergent Laplace transform
`s⁻¹ F` at `s`. -/
theorem hasLaplace_intervalIntegral {f : ℝ → E} {s : ℂ} (hs : 0 < s.re) {F : E}
    (hF : HasLaplace f s F) :
    HasLaplace (fun t ↦ ∫ u in (0 : ℝ)..t, f u) s (s⁻¹ • F) := by
  have h := hasLaplace_fractionalIntegral one_pos hs hF
  rwa [funext (fractionalIntegral_one f), Complex.ofReal_one, Complex.cpow_neg_one] at h

end TauCeti
