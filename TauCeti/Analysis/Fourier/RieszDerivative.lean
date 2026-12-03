/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz derivatives of Schwartz functions

We define `SchwartzMap.rieszDeriv` using Mathlib’s inverse Fourier transform with the
homogeneous symbol `(2 * Real.pi * ‖ξ‖) ^ s`. We show that the weighted transform is integrable
for orders above minus the dimension using `TauCeti.integrableOn_norm_rpow_ball`, and use
Schwartz Fourier inversion to obtain
`SchwartzMap.rieszDeriv_zero`.
-/

public section

open FourierTransform MeasureTheory
open scoped SchwartzMap

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The order-`s` Riesz derivative is the inverse Fourier transform of the Fourier transform
weighted by `(2 * Real.pi * ‖ξ‖) ^ s`. See `integrable_rieszDeriv_symbol_smul_fourier` for the
convergence range. The output is a function, not a Schwartz map. -/
noncomputable def rieszDeriv (f : 𝓢(E, ℂ)) (s : ℝ) : E → ℂ :=
  𝓕⁻ (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ)

/-- Evaluating the Riesz derivative at `x` evaluates the inverse Fourier transform of the
weighted transform at `x`. -/
@[simp] theorem rieszDeriv_apply (f : 𝓢(E, ℂ)) (s : ℝ) (x : E) :
    f.rieszDeriv s x = 𝓕⁻ (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) x := by
  rw [rieszDeriv]

/-- The weighted Fourier transform defining `rieszDeriv` is integrable when the order is
strictly greater than minus the dimension. -/
theorem integrable_rieszDeriv_symbol_smul_fourier (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) := by
  have hc : 0 ≤ 2 * Real.pi := by positivity
  simp only [Real.mul_rpow hc (norm_nonneg _), mul_smul]
  apply Integrable.smul
  have hmeas : Measurable (fun ξ ↦ ‖ξ‖ ^ s • 𝓕 f ξ) :=
    (measurable_norm.pow_const s).smul (𝓕 f).continuous.measurable
  have hball : IntegrableOn (fun ξ ↦ ‖ξ‖ ^ s • 𝓕 f ξ) (Metric.ball 0 1) := by
    have hkernel : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ s) (Metric.ball 0 1) :=
      TauCeti.integrableOn_norm_rpow_ball hs
    refine (hkernel.const_mul (SchwartzMap.seminorm ℝ 0 0 (𝓕 f))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _), mul_comm]
    gcongr
    exact (𝓕 f).norm_le_seminorm ℝ ξ
  have htail : IntegrableOn (fun ξ ↦ ‖ξ‖ ^ s • 𝓕 f ξ) (Metric.ball 0 1)ᶜ := by
    refine ((𝓕 f).integrable_pow_mul volume ⌈s⌉₊).integrableOn.mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ξ hξ
    have hξnorm : 1 ≤ ‖ξ‖ := by
      simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hξ
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _)]
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hξnorm (Nat.le_ceil s)
  simpa only [Set.union_compl_self, integrableOn_univ] using hball.union htail

/-- The order-zero Riesz derivative is the original Schwartz function. -/
@[simp] theorem rieszDeriv_zero (f : 𝓢(E, ℂ)) : f.rieszDeriv 0 = (f : E → ℂ) := by
  have h : (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (0 : ℝ) • 𝓕 f ξ) =
      ((𝓕 f : 𝓢(E, ℂ)) : E → ℂ) := by
    funext ξ
    simp only [Real.rpow_zero, one_smul]
  funext x
  rw [rieszDeriv_apply, h, ← fourierInv_coe, fourierInv_fourier_eq]

end SchwartzMap
