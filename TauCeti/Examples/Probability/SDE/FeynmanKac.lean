/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Probability.SDE.StrongSolution.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.SDE.FeynmanKac

/-!
# A check of the Feynman–Kac formula

Brownian motion started at `x` is the strong solution of `dX = dW`, `X 0 = x`. The function
`u(t, y) = sin y` solves `∂u/∂t + 1/2 ∂²u/∂y² + 1/2 u = 0`, so the Feynman–Kac formula with the
potential `q = 1/2` gives `sin x = exp (T / 2) E[sin (x + W T)]`. This agrees with the Gaussian
integral `E[sin (x + W T)] = exp (-T / 2) sin x`, and it fails if the sign of the potential or the
factor `1/2` of the second derivative is changed.

## Main results

* `TauCeti.Examples.FeynmanKac.isStrongSolution_const_add`: Brownian motion started at `x` is a
  strong solution of `dX = dW`.
* `TauCeti.Examples.FeynmanKac.sin_eq_exp_mul_integral_sin`: the formula for `u(t, y) = sin y`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 5.7.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.FeynmanKac

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-- Brownian motion started at `x` is a strong solution of `dX = dW` with initial value `x`. -/
theorem isStrongSolution_const_add (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hprog : IsStronglyProgressive ℱ W) (x : ℝ) :
    IsStrongSolution ℱ P W 0 1 (fun _ ↦ x) fun t ω ↦ x + W t ω where
  measurable_drift := measurable_const
  measurable_diffusion := measurable_const
  isStronglyProgressive t := (hprog t).const_add x
  ae_continuous := hc.mono fun _ h ↦ h.const_add x
  ae_integrable_drift := .of_forall fun _ _ ↦ integrable_zero _ _ _
  exists_isItoIntegral := ⟨_, W, .one hc hW.eval_zero_ae_eq_zero, fun _ ↦ .rfl,
    .of_forall fun _ _ ↦ by simp⟩

/-- **The Feynman–Kac formula for `u(t, y) = sin y`.** Every strong solution `X` of `dX = dW` with
initial value `x` satisfies `sin x = exp (T / 2) E[sin (X T)]`. -/
theorem sin_eq_exp_mul_integral_sin {X : ℝ≥0 → Ω → ℝ} {x : ℝ}
    (hX : IsStrongSolution ℱ P W 0 1 (fun _ ↦ x) X) (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) :
    Real.sin x = Real.exp (T / 2) * ∫ ω, Real.sin (X T ω) ∂P := by
  have h := feynmanKac_scalar (T := T) (q := fun _ _ ↦ 1 / 2) (u := fun _ y ↦ Real.sin y)
    hX hW measurable_const ⟨|1 / 2|, fun _ _ _ ↦ le_rfl⟩
    (Real.contDiff_sin.comp contDiff_snd) ⟨1, fun _ _ y ↦ Real.abs_sin_le_one y⟩ fun t _ y ↦ by
      simp [iteratedDeriv_succ]
  rw [h, integral_const_mul]
  simp [Measure.real, div_eq_mul_inv]

end TauCeti.Examples.FeynmanKac
