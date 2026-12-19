/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierTransformDeriv

/-!
# The Airy group on Schwartz functions

The Airy group `W(t) = e^{-t∂ₓ³}` on the real line is the Fourier multiplier with symbol
`exp(i t (2πξ)³)`: since `∂ₓ` has symbol `2πiξ`, the function `u(t) = W(t) f` solves the Airy
equation `∂ₜu + ∂ₓ³u = 0`, the linear part of the Korteweg–de Vries equation. Composed with the
Riesz derivative `D^σ` of symbol `(2π|ξ|)^σ`, the operator `D^σ W(t)` acts on a Schwartz function
`f` by the inverse Fourier integral

`D^σ W(t) f (x) = ∫ 𝐞(xξ) (2π|ξ|)^σ exp(i t (2πξ)³) 𝓕f(ξ) dξ`,

which converges absolutely for `σ > -1`. This file defines it as `SchwartzMap.rieszAiry f σ t`.
At time `0` it is the Riesz derivative `SchwartzMap.rieszDeriv f σ`, and in particular
`rieszAiry f 0 0 = f`. For `σ > -1` it is linear in `f` and differentiable in the space variable,
the derivative being `D^σ ∂ₓ W(t) f`, the inverse Fourier integral with the extra factor `2πiξ`.

## Main definitions

* `SchwartzMap.rieszAiry f σ t`: the function `D^σ W(t) f` on `ℝ`.

## Main statements

* `SchwartzMap.rieszAiry_zero_time`: at time `0`, `rieszAiry f σ 0` is the Riesz derivative.
* `SchwartzMap.hasDerivAt_rieszAiry`: for `σ > -1`, `rieszAiry f σ t` is differentiable, with
  derivative the inverse Fourier integral of `2πiξ (2π|ξ|)^σ exp(i t (2πξ)³) 𝓕f(ξ)`.

## References

* C. E. Kenig, G. Ponce, L. Vega, *Oscillatory integrals and regularity of dispersive equations*,
  Indiana Univ. Math. J. 40 (1991), Section 4.
-/

public section

open FourierTransform MeasureTheory Real
open scoped SchwartzMap

namespace SchwartzMap

/-- The symbol `(2π|ξ|)^σ exp(i t (2πξ)³)` of `D^σ W(t)` times the Fourier transform of `f`. -/
private noncomputable def rieszAirySymbol (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) (ξ : ℝ) : ℂ :=
  (2 * π * ‖ξ‖) ^ σ • (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ)

/-- `D^σ W(t) f` for the Airy group `W(t) = e^{-t∂ₓ³}`: the inverse Fourier integral of
`(2π|ξ|)^σ exp(i t (2πξ)³) 𝓕f(ξ)`. For `σ = 0` it is the Airy evolution `W(t) f`, the solution
of `∂ₜu + ∂ₓ³u = 0` with `u(0) = f` written on the Fourier side. The integral converges absolutely
for `σ > -1`. -/
noncomputable def rieszAiry (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) : ℝ → ℂ :=
  𝓕⁻ fun ξ ↦
    (2 * π * ‖ξ‖) ^ σ • (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ)

private theorem rieszAiry_eq_fourierInv_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) :
    f.rieszAiry σ t = 𝓕⁻ (rieszAirySymbol f σ t) :=
  rfl

/-- Evaluating `rieszAiry` at `x` evaluates the inverse Fourier integral of its symbol times
`𝓕 f` at `x`. Like `SchwartzMap.rieszDeriv_apply`, it stays out of the simp set. -/
theorem rieszAiry_apply (f : 𝓢(ℝ, ℂ)) (σ t x : ℝ) :
    f.rieszAiry σ t x =
      𝓕⁻ (fun ξ ↦ (2 * π * ‖ξ‖) ^ σ •
        (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ)) x := by
  rw [rieszAiry]

/-- At time `0`, `D^σ W(0) f` is the Riesz derivative `D^σ f`. -/
@[simp] theorem rieszAiry_zero_time (f : 𝓢(ℝ, ℂ)) (σ : ℝ) :
    f.rieszAiry σ 0 = f.rieszDeriv σ := by
  funext x
  simp only [rieszAiry_apply, rieszDeriv_apply, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    one_mul]

/-- The norm of the Airy symbol times `𝓕 f` is the norm of the Riesz symbol times `𝓕 f`: the
factor `exp(i t (2πξ)³)` is unimodular. -/
private theorem norm_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) (σ t ξ : ℝ) :
    ‖rieszAirySymbol f σ t ξ‖ = ‖(2 * π * ‖ξ‖) ^ σ • 𝓕 f ξ‖ := by
  rw [rieszAirySymbol, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_smul]

private theorem aestronglyMeasurable_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) :
    AEStronglyMeasurable (rieszAirySymbol f σ t) volume := by
  unfold rieszAirySymbol
  exact ((measurable_const.mul measurable_norm).pow_const σ).aestronglyMeasurable.smul
    ((Continuous.mul (by fun_prop) (𝓕 f).continuous).aestronglyMeasurable)

/-- For `σ > -1`, the symbol of `D^σ W(t)` times `𝓕 f` is integrable. -/
private theorem integrable_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    Integrable (rieszAirySymbol f σ t) := by
  have h := f.integrable_rieszDeriv_symbol_smul_fourier (s := σ) (by simpa using hσ)
  exact h.congr' (aestronglyMeasurable_rieszAirySymbol f σ t)
    (Filter.Eventually.of_forall fun ξ ↦ (norm_rieszAirySymbol f σ t ξ).symm)

/-- For `σ > -1`, the first moment of the symbol of `D^σ W(t)` times `𝓕 f` is integrable. -/
private theorem integrable_smul_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    Integrable fun ξ : ℝ ↦ ξ • rieszAirySymbol f σ t ξ := by
  have h := (f.integrable_rieszDeriv_symbol_smul_fourier (s := σ + 1)
    (by simp only [Module.finrank_self, Nat.cast_one]; linarith)).smul (2 * π)⁻¹
  refine h.mono ((measurable_id.aestronglyMeasurable).smul
    (aestronglyMeasurable_rieszAirySymbol f σ t)) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hξ : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  -- The `σ + 1` symbol divided by `2π` is `‖ξ‖` times the `σ` symbol.
  have key : (2 * π)⁻¹ • ((2 * π * ‖ξ‖) ^ (σ + 1) • 𝓕 f ξ) =
      ‖ξ‖ • ((2 * π * ‖ξ‖) ^ σ • 𝓕 f ξ) := by
    rw [Real.rpow_add_one' hξ (by linarith), smul_smul, smul_smul]
    congr 1
    field_simp
  simp only [Pi.smul_apply]
  rw [key, norm_smul, norm_smul, norm_norm, norm_rieszAirySymbol]

/-- For `σ > -1`, `D^σ W(t)` preserves sums of Schwartz functions. -/
theorem rieszAiry_add (f g : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    (f + g).rieszAiry σ t = f.rieszAiry σ t + g.rieszAiry σ t := by
  have h : rieszAirySymbol (f + g) σ t = rieszAirySymbol f σ t + rieszAirySymbol g σ t := by
    funext ξ
    simp only [rieszAirySymbol, FourierTransform.fourier_add, _root_.add_apply, Pi.add_apply,
      mul_add, smul_add]
  simp only [rieszAiry_eq_fourierInv_rieszAirySymbol, h]
  exact (integrable_rieszAirySymbol f hσ t).fourierInv_add (integrable_rieszAirySymbol g hσ t)

/-- `D^σ W(t)` commutes with complex scalar multiplication at every order. -/
@[simp] theorem rieszAiry_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) :
    (c • f).rieszAiry σ t = c • f.rieszAiry σ t := by
  have h : rieszAirySymbol (c • f) σ t = c • rieszAirySymbol f σ t := by
    funext ξ
    simp only [rieszAirySymbol, FourierTransform.fourier_smul, _root_.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_left_comm, mul_smul_comm]
  rw [rieszAiry_eq_fourierInv_rieszAirySymbol, rieszAiry_eq_fourierInv_rieszAirySymbol, h,
    Real.fourierInv_const_smul]

/-- `D^σ W(t)` maps the zero Schwartz function to zero at every order. -/
@[simp] theorem zero_rieszAiry (σ t : ℝ) : (0 : 𝓢(ℝ, ℂ)).rieszAiry σ t = 0 := by
  simpa only [zero_smul] using rieszAiry_smul (0 : ℂ) (0 : 𝓢(ℝ, ℂ)) σ t

/-- For `σ > -1`, `D^σ W(t) f` is differentiable at every point, and its derivative is
`D^σ ∂ₓ W(t) f`: the inverse Fourier integral of `2πiξ (2π|ξ|)^σ exp(i t (2πξ)³) 𝓕f(ξ)`. -/
theorem hasDerivAt_rieszAiry (f : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t x : ℝ) :
    HasDerivAt (f.rieszAiry σ t)
      (𝓕⁻ (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • ((2 * π * ‖ξ‖) ^ σ •
        (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ))) x) x := by
  rw [rieszAiry_eq_fourierInv_rieszAirySymbol]
  simpa only [rieszAirySymbol] using Real.hasDerivAt_fourierInv
    (integrable_rieszAirySymbol f hσ t) (integrable_smul_rieszAirySymbol f hσ t) x

/-- For `σ > -1`, the derivative of `D^σ W(t) f` is the inverse Fourier integral of
`2πiξ (2π|ξ|)^σ exp(i t (2πξ)³) 𝓕f(ξ)`. -/
theorem deriv_rieszAiry (f : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    deriv (f.rieszAiry σ t) =
      𝓕⁻ (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • ((2 * π * ‖ξ‖) ^ σ •
        (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ))) := by
  funext x
  exact (f.hasDerivAt_rieszAiry hσ t x).deriv

end SchwartzMap
