/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Gradients of slices of a function on a product

For a scalar function `f` on `D × E`, with `E` a Hilbert space, the gradient of the
second-variable slice `y ↦ f (a, y)` is the Riesz representative of the derivative of `f`
restricted to the second factor. Over `ℝ`, the field of these slice gradients is continuous when
`f` is `C¹`, and differentiable at every point near which `f` is differentiable and at which the
derivative of `f` is differentiable, with derivative read off the second derivative of `f`.

## Main statements

* `TauCeti.gradient_slice_right`: `∇ (fun y ↦ f (a, y)) b = (toDual 𝕜 E).symm (df(a, b) ∘ inr)`.
* `TauCeti.continuous_gradient_slice_right`: the gradients of the second-variable slices of a
  `C¹` function of two variables are continuous in both variables.
* `TauCeti.hasFDerivAt_gradient_slice_right`: the derivative of
  `q ↦ ∇ (fun y ↦ f (q.1, y)) q.2` at `p` is `X ↦ (toDual ℝ E).symm (f'' X ∘ inr)`, where `f''`
  is the derivative of `fderiv ℝ f` at `p`.
* `TauCeti.hasFDerivAt_norm_gradient_slice_right`: where the slice gradient `g` at `p` is
  nonzero, the derivative of `q ↦ ‖∇ (fun y ↦ f (q.1, y)) q.2‖` at `p` is
  `X ↦ ‖g‖⁻¹ f'' X (0, g)`.
-/

public section

open Filter InnerProductSpace
open scoped Gradient Topology

namespace TauCeti

/-- The gradient of the second-variable slice `y ↦ f (a, y)` of a function differentiable at
`(a, b)` is the Riesz representative of the derivative of `f` restricted to the second factor. -/
theorem gradient_slice_right {𝕜 D E : Type*} [RCLike 𝕜] [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {f : D × E → 𝕜} {a : D} {b : E} (hf : DifferentiableAt 𝕜 f (a, b)) :
    ∇ (fun y ↦ f (a, y)) b =
      (toDual 𝕜 E).symm ((fderiv 𝕜 f (a, b)).comp (ContinuousLinearMap.inr 𝕜 D E)) := by
  rw [gradient, fderiv_slice_right hf]

/-- Over `ℝ`, the gradient `∇ (f a) y` of the second-variable slices of a `C¹` function of `(a, y)`
is continuous in `(a, y)`, as is the derivative (`TauCeti.continuous_fderiv_slice_right`). -/
theorem continuous_gradient_slice_right {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : D → E → ℝ}
    (hf : ContDiff ℝ 1 fun p : D × E ↦ f p.1 p.2) :
    Continuous fun p : D × E ↦ ∇ (f p.1) p.2 :=
  (toDual ℝ E).symm.continuous.comp (continuous_fderiv_slice_right hf)

/-- Over `ℝ`, if `f` is differentiable near `p` and `fderiv ℝ f` has derivative `f''` at `p`, the
field `q ↦ ∇ (fun y ↦ f (q.1, y)) q.2` of second-variable slice gradients has derivative
`X ↦ (toDual ℝ E).symm (f'' X ∘ inr)` at `p`. -/
theorem hasFDerivAt_gradient_slice_right {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : D × E → ℝ}
    {f'' : D × E →L[ℝ] D × E →L[ℝ] ℝ} {p : D × E} (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)
    (hf'' : HasFDerivAt (fderiv ℝ f) f'' p) :
    HasFDerivAt (fun q : D × E ↦ ∇ (fun y ↦ f (q.1, y)) q.2)
      ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((ContinuousLinearMap.compL ℝ E (D × E) ℝ).flip (ContinuousLinearMap.inr ℝ D E)).comp
          f'')) p := by
  set R := (ContinuousLinearMap.compL ℝ E (D × E) ℝ).flip (ContinuousLinearMap.inr ℝ D E)
  have hR := HasFDerivAt.comp (𝕜 := ℝ) (g := R) p R.hasFDerivAt hf''
  refine ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p
    hR).congr_of_eventuallyEq (hf.mono fun q hq ↦ ?_)
  simp [R, gradient_slice_right (a := q.1) (b := q.2) hq]

/-- Over `ℝ`, if `f` is differentiable near `p`, `fderiv ℝ f` has derivative `f''` at `p` and the
slice gradient `g = ∇ (fun y ↦ f (p.1, y)) p.2` is nonzero, the norm
`q ↦ ‖∇ (fun y ↦ f (q.1, y)) q.2‖` of the field of second-variable slice gradients has derivative
`X ↦ ‖g‖⁻¹ f'' X (0, g)` at `p`. -/
theorem hasFDerivAt_norm_gradient_slice_right {D E : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : D × E → ℝ} {f'' : D × E →L[ℝ] D × E →L[ℝ] ℝ} {p : D × E}
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q) (hf'' : HasFDerivAt (fderiv ℝ f) f'' p)
    (hg : ∇ (fun y ↦ f (p.1, y)) p.2 ≠ 0) :
    HasFDerivAt (fun q : D × E ↦ ‖∇ (fun y ↦ f (q.1, y)) q.2‖)
      (‖∇ (fun y ↦ f (p.1, y)) p.2‖⁻¹ • f''.flip (0, ∇ (fun y ↦ f (p.1, y)) p.2)) p := by
  have h := (hasFDerivAt_gradient_slice_right hf hf'').norm_sq.sqrt (by simpa using hg)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X ↦ ?_)
  set g := ∇ (fun y ↦ f (p.1, y)) p.2
  have hX : ⟪g, (toDual ℝ E).symm ((f'' X).comp (ContinuousLinearMap.inr ℝ D E))⟫_ℝ =
      f'' X (0, g) := by
    rw [real_inner_comm, inner_toDual_symm_comp_inr]
  simp [hX, mul_assoc]

end TauCeti
