/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Laplace transforms of parametric integrals

For s-finite measures `μ` and `ν`, if `F(·, x)` has the Laplace transform `L(x)` at `s`
for almost every `x`, then
`t ↦ ∫ F(t, x) dν(x)` has the Laplace transform `∫ L(x) dν(x)`, provided
`exp (-s t) F(t, x)` is integrable in both variables together.

## Main results

* `TauCeti.hasLaplace_integral`: the Laplace transform under an integral over a parameter.
* `TauCeti.hasLaplace_integral_of_norm_le`: the case of the half-line `(0, ∞)` with a jointly
  a.e. strongly measurable integrand bounded by `exp (β t) g(x)`, `β < Re s`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ν : Measure α} [SFinite ν] {F : ℝ → α → E} {L : α → E} {s : ℂ}

/-- **The Laplace transform of a parametric integral** (Fubini's theorem).
For s-finite `μ` and `ν`, if `F(·, x)` has the
Laplace transform `L x` at `s` for `ν`-almost every `x`, and `exp (-s t) • F t x` is integrable for
the product measure, then `t ↦ ∫ x, F t x ∂ν` has the Laplace transform `∫ x, L x ∂ν` at `s`. -/
theorem hasLaplace_integral {μ : Measure ℝ} [SFinite μ]
    (hF : Integrable (fun p : ℝ × α ↦ Complex.exp (-s * p.1) • F p.1 p.2) (μ.prod ν))
    (hL : ∀ᵐ x ∂ν, HasLaplace (F · x) s (L x) μ) :
    HasLaplace (fun t ↦ ∫ x, F t x ∂ν) s (∫ x, L x ∂ν) μ := by
  refine HasLaplace.intro ?_ ?_
  · simpa only [integral_smul] using hF.integral_prod_left
  · simp_rw [← integral_smul]
    rw [integral_integral_swap hF]
    exact integral_congr_ae (hL.mono fun x hx ↦ hx.integral_eq)

/-- The Laplace transform of a parametric integral over `(0, ∞)` for a dominated integrand.
Suppose `ν` is s-finite and `F` is jointly a.e. strongly measurable for the product of Lebesgue
measure on `(0, ∞)` and `ν`. If
`‖F t x‖ ≤ exp (β t) g x` almost everywhere with `β < Re s` and `g` integrable, and `F(·, x)` has
the Laplace transform `L x` at `s` for almost every `x`, then `t ↦ ∫ x, F t x ∂ν` has the Laplace
transform `∫ x, L x ∂ν` at `s`. -/
theorem hasLaplace_integral_of_norm_le {β : ℝ} (hβ : β < s.re) {g : α → ℝ} (hg : Integrable g ν)
    (hF : AEStronglyMeasurable (fun p : ℝ × α ↦ F p.1 p.2) ((volume.restrict (Ioi 0)).prod ν))
    (hFg : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod ν,
      ‖F p.1 p.2‖ ≤ Real.exp (β * p.1) * g p.2)
    (hL : ∀ᵐ x ∂ν, HasLaplace (F · x) s (L x)) :
    HasLaplace (fun t ↦ ∫ x, F t x ∂ν) s (∫ x, L x ∂ν) := by
  refine hasLaplace_integral ?_ hL
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hβ) 0).mul_prod hg).mono' (.smul (by fun_prop) hF)
    (hFg.mono fun p hp ↦ ?_)
  rw [mul_comm] at hp
  simpa only [neg_sub, mul_comm (g p.2)] using
    norm_cexp_neg_mul_smul_le_mul_exp (f := fun t ↦ F t p.2) (s := s) hp

end TauCeti
