/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Products of a function of time and a function of space

Space-time test functions are often products `χ(t) ζ(x)` on `ℝ × E`, or products `χ(t) G(t, x)`
of a cutoff in time with a space-time function. This file records their derivative in a
space-time direction `(1, w)`. Their supports are in `TauCeti.Topology.Algebra.Support.Prod`.

## Main declarations

* `TauCeti.fderiv_fst_mul_snd_apply`: the derivative of `χ(t) ζ(x)` in the direction `(1, w)`.
* `TauCeti.fderiv_fst_mul_apply`: the derivative of `χ(t) G(t, x)` in the direction `(1, w)`.
-/

public section

open ContinuousLinearMap Function Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space-time derivative of `χ(t) ζ(x)` in the direction `(1, w)`. -/
theorem fderiv_fst_mul_snd_apply {χ : ℝ → ℝ} {ζ : E → ℝ} {t : ℝ} {x : E}
    (hχ : DifferentiableAt ℝ χ t) (hζ : DifferentiableAt ℝ ζ x) (w : E) :
    fderiv ℝ (fun p : ℝ × E ↦ χ p.1 * ζ p.2) (t, x) (1, w) =
      deriv χ t * ζ x + χ t * fderiv ℝ ζ x w := by
  have h₁ : HasFDerivAt (fun p : ℝ × E ↦ χ p.1)
      ((fderiv ℝ χ t).comp (ContinuousLinearMap.fst ℝ ℝ E)) (t, x) :=
    hχ.hasFDerivAt.comp (t, x) hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun p : ℝ × E ↦ ζ p.2)
      ((fderiv ℝ ζ x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) :=
    hζ.hasFDerivAt.comp (t, x) hasFDerivAt_snd
  rw [(h₁.fun_mul h₂).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, deriv]
  ring

/-- The space-time derivative of `χ(t) G(t, x)` in the direction `(1, w)`. -/
theorem fderiv_fst_mul_apply {χ : ℝ → ℝ} {G : ℝ × E → ℝ} {t : ℝ} {x : E}
    (hχ : DifferentiableAt ℝ χ t) (hG : DifferentiableAt ℝ G (t, x)) (w : E) :
    fderiv ℝ (fun p : ℝ × E ↦ χ p.1 * G p) (t, x) (1, w) =
      deriv χ t * G (t, x) + χ t * fderiv ℝ G (t, x) (1, w) := by
  have h₁ : HasFDerivAt (fun p : ℝ × E ↦ χ p.1)
      ((fderiv ℝ χ t).comp (ContinuousLinearMap.fst ℝ ℝ E)) (t, x) :=
    hχ.hasFDerivAt.comp (t, x) hasFDerivAt_fst
  rw [(h₁.fun_mul hG.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, deriv]
  ring

end TauCeti
