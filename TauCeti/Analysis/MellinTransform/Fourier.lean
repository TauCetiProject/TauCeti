/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Mellin transforms on vertical lines as Fourier transforms

On the vertical line `re s = σ`, the substitution `t = e ^ (-u)` turns the Mellin transform
`mellin f (σ + s i)` into the Fourier transform, at `s / (2π)`, of
`u ↦ (e ^ (-u)) ^ σ f(e ^ (-u))`. This is Mathlib's `mellin_eq_fourier` with the weight written
as a real power and the frequency as a scalar multiple, the form in which Fourier-side `Lᵖ`
bounds and rescalings apply directly.

In the same variable `u`, the inverse Mellin transform along that line is `e ^ (σ u)` times an
inverse Fourier transform; this is Mathlib's `mellinInv_eq_fourierInv` at `x = e ^ (-u)`.

## Main declarations

* `TauCeti.mellin_eq_fourier_exp_neg`: on a vertical line, the Mellin transform is a Fourier
  transform in the variable `u = -log t`.
* `Filter.Tendsto.eLpNorm_mellin_indicator_Icc_of_fourier` transfers convergence of the
  Fourier transforms of logarithmic truncations to the Mellin transforms on a vertical line.
* `TauCeti.mellinInv_exp_neg_eq_fourierInv`: at `e ^ (-u)`, the inverse Mellin transform along a
  vertical line is a weighted inverse Fourier transform at `u`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- On the vertical line `re s = σ`, the Mellin transform is the Fourier transform, at
`s / (2π)`, of `u ↦ (e ^ (-u)) ^ σ f(e ^ (-u))`. -/
theorem mellin_eq_fourier_exp_neg (f : ℝ → X) (σ s : ℝ) :
    mellin f (σ + s * I) =
      𝓕 (fun u : ℝ ↦ Real.exp (-u) ^ σ • f (Real.exp (-u))) ((2 * π)⁻¹ • s) := by
  have hG : (fun u : ℝ ↦ Real.exp (-(σ + s * I).re * u) • f (Real.exp (-u))) =
      fun u ↦ Real.exp (-u) ^ σ • f (Real.exp (-u)) := by
    ext u
    simp [← Real.exp_mul, mul_comm σ u]
  rw [mellin_eq_fourier, hG, smul_eq_mul, inv_mul_eq_div]
  simp

/-- A specified Fourier limit for logarithmic truncations gives the Mellin limit
on the vertical line after rescaling frequency by `1 / (2π)`. -/
theorem _root_.Filter.Tendsto.eLpNorm_mellin_indicator_Icc_of_fourier
    {q : ℝ≥0∞} {f v : ℝ → X} {σ : ℝ}
    (hlim : Tendsto (fun ρ : ℝ ↦ eLpNorm
      (𝓕 (fun u ↦ (Icc ρ⁻¹ ρ).indicator (fun t ↦ t ^ σ • f t) (Real.exp (-u))) - v)
        q volume) atTop (𝓝 0)) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm (fun s : ℝ ↦
      mellin ((Icc ρ⁻¹ ρ).indicator f) (σ + s * I) - v ((2 * π)⁻¹ • s)) q volume)
        atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)))
    hlim (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  refine h.congr fun ρ ↦ ?_
  simpa only [mellin_eq_fourier_exp_neg, indicator_smul_apply, Module.finrank_self,
    Nat.cast_one, abs_of_pos Real.two_pi_pos, Pi.sub_apply] using
    (Measure.eLpNorm_comp_inv_smul volume
      (𝓕 (fun u ↦ (Icc ρ⁻¹ ρ).indicator (fun t ↦ t ^ σ • f t) (Real.exp (-u))) - v)
      Real.two_pi_pos.ne' q).symm

/-- At `e ^ (-u)`, the inverse Mellin transform of `G` along the vertical line `re s = σ` is
`e ^ (σ u)` times the inverse Fourier transform, at `u`, of `ξ ↦ G(σ + 2π ξ i)`. No integrability
of `G` is needed. -/
theorem mellinInv_exp_neg_eq_fourierInv (σ : ℝ) (G : ℂ → X) (u : ℝ) :
    mellinInv σ G (Real.exp (-u)) =
      Real.exp (σ * u) • 𝓕⁻ (fun ξ : ℝ ↦ G (σ + 2 * π * ξ * I)) u := by
  rw [mellinInv_eq_fourierInv σ G (Real.exp_pos _), Real.log_exp, neg_neg, ← ofReal_neg,
    ofReal_exp_cpow_smul, neg_mul_neg]

end TauCeti
