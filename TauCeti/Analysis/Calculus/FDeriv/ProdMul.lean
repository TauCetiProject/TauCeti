/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Support
import TauCeti.Topology.Algebra.Support

/-!
# Products of a function of time and a function of space

Space-time test functions are often products `χ(t) ζ(x)` on `ℝ × E`, or products `χ(t) G(t, x)`
of a cutoff in time with a space-time function. This file records their support and their
derivative in a space-time direction `(1, w)`.

## Main declarations

* `TauCeti.tsupport_fst_mul_snd_subset`: the topological support of `χ(t) ζ(x)` lies in
  `tsupport χ ×ˢ tsupport ζ`.
* `TauCeti.hasCompactSupport_fst_mul_snd`: `χ(t) ζ(x)` has compact support when `χ` and `ζ` do.
* `TauCeti.fderiv_fst_mul_snd_apply`: the derivative of `χ(t) ζ(x)` in the direction `(1, w)`.
* `TauCeti.fderiv_mul_fst_apply`: the derivative of `χ(t) G(t, x)` in the direction `(1, w)`.
-/

public section

open ContinuousLinearMap Function Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The topological support of the product `χ(t) ζ(x)` lies in `tsupport χ ×ˢ tsupport ζ`. -/
theorem tsupport_fst_mul_snd_subset (χ : ℝ → ℝ) (ζ : E → ℝ) :
    tsupport (fun p : ℝ × E ↦ χ p.1 * ζ p.2) ⊆ tsupport χ ×ˢ tsupport ζ := by
  simpa only [smul_eq_mul, mul_comm] using tsupport_snd_smul_fst_subset ζ χ

omit [NormedSpace ℝ E] in
/-- The product `χ(t) ζ(x)` of compactly supported functions has compact support. -/
theorem hasCompactSupport_fst_mul_snd {χ : ℝ → ℝ} {ζ : E → ℝ} (hχc : HasCompactSupport χ)
    (hζc : HasCompactSupport ζ) : HasCompactSupport (fun p : ℝ × E ↦ χ p.1 * ζ p.2) :=
  (hχc.prod hζc).of_isClosed_subset (isClosed_tsupport _) (tsupport_fst_mul_snd_subset χ ζ)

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
theorem fderiv_mul_fst_apply {χ : ℝ → ℝ} {G : ℝ × E → ℝ} {t : ℝ} {x : E}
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
