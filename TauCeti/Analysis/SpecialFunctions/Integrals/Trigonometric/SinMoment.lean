/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The first sine moment of a harmonic oscillator

The integral of `sin θ * g θ` over `[0, π]` for a solution of `g'' = -ν² g` reduces to
endpoint values after multiplication by `1 - ν²`. It gives the first moment in the
sine-power recurrence and evaluates Fourier coefficients of the absolute value of sine.
-/

public section

open MeasureTheory
open scoped Real

namespace Complex

/-- The first moment: `(1 - ν²) ∫₀^π sin θ g(θ) dθ = g(π) + g(0)` for `g'' = -ν² g`. -/
theorem one_sub_sq_mul_integral_sin_mul {ν : ℂ} {g g₁ : ℝ → ℂ}
    (hg : ∀ θ, HasDerivAt g (g₁ θ) θ) (hg₁ : ∀ θ, HasDerivAt g₁ (-ν ^ 2 * g θ) θ) :
    (1 - ν ^ 2) * ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) * g θ = g π + g 0 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ => (hg θ).continuousAt
  have hd : ∀ θ, HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ) * g₁ θ - (Real.cos θ : ℂ) * g θ)
      ((1 - ν ^ 2) * ((Real.sin θ : ℂ) * g θ)) θ := by
    intro θ
    convert ((Real.hasDerivAt_sin θ).ofReal_comp.mul (hg₁ θ)).sub
      ((Real.hasDerivAt_cos θ).ofReal_comp.mul (hg θ)) using 1
    simp only [ofReal_neg]
    ring
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hd θ) ((by fun_prop : Continuous fun θ : ℝ =>
      (1 - ν ^ 2) * ((Real.sin θ : ℂ) * g θ)).intervalIntegrable 0 π)]
  simp

end Complex
