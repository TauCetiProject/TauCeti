/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion

/-!
# Mellin transforms on vertical lines as Fourier transforms

On the vertical line `re s = σ`, the substitution `t = e ^ (-u)` turns the Mellin transform
`mellin f (σ + s i)` into the Fourier transform, at `s / (2π)`, of
`u ↦ (e ^ (-u)) ^ σ f(e ^ (-u))`. This is Mathlib's `mellin_eq_fourier` with the weight written
as a real power and the frequency as a scalar multiple, the form in which Fourier-side `Lᵖ`
bounds and rescalings apply directly.

## Main declarations

* `TauCeti.mellin_eq_fourier_exp_neg`: on a vertical line, the Mellin transform is a Fourier
  transform in the variable `u = -log t`.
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

end TauCeti
