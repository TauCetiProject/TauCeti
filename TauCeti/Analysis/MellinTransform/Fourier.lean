/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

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
* `TauCeti.mellinInv_exp_neg_eq_fourierInv`: at `e ^ (-u)`, the inverse Mellin transform along a
  vertical line is a weighted inverse Fourier transform at `u`.
-/

public section

open Complex
open scoped FourierTransform Real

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

/-- At `e ^ (-u)`, the inverse Mellin transform of `G` along the vertical line `re s = σ` is
`e ^ (σ u)` times the inverse Fourier transform, at `u`, of `ξ ↦ G(σ + 2π ξ i)`. No integrability
of `G` is needed. -/
theorem mellinInv_exp_neg_eq_fourierInv (σ : ℝ) (G : ℂ → X) (u : ℝ) :
    mellinInv σ G (Real.exp (-u)) =
      Real.exp (σ * u) • 𝓕⁻ (fun ξ : ℝ ↦ G (σ + 2 * π * ξ * I)) u := by
  rw [mellinInv_eq_fourierInv σ G (Real.exp_pos _), Real.log_exp, neg_neg, ← ofReal_neg,
    ofReal_exp_cpow_smul, neg_mul_neg]

end TauCeti
