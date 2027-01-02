/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Laplacian as the trace of the Hessian endomorphism

For a scalar function `f` on a finite-dimensional real inner product space `E`, the derivative of
the gradient, `TauCeti.iteratedGradientChain f 1 x : E →L[ℝ] E`, is the Hessian of `f` at `x`
represented as an endomorphism of `E`. This file records that its trace is the Laplacian:
`Δ f x = tr (D∇f x)`. The identity is basis-free, and holds without any differentiability
hypothesis because both sides are built from Mathlib's totalized Fréchet derivative.

It is the classical form of the statement that the Laplacian of a Sobolev function in
`W^{2,p}` is the trace of its weak Hessian, which identifies `Δ` with a bounded linear image of the
second derivatives in `Lᵖ` estimates.

Since the divergence of a vector field is the trace of its derivative, it follows that the field
`f ∇g - g ∇f` of Green's second identity has divergence `f Δg - g Δf`.

## Main declarations

* `TauCeti.laplacian_eq_trace_iteratedGradientChain_one`: `Δ f x = tr (D∇f x)`.
* `TauCeti.laplacian_eq_trace_fderiv_gradient`: the same identity with `D∇f x` written as
  `fderiv ℝ (∇ f) x`.
* `ContDiffAt.smul_gradient_sub_smul_gradient`: the field `f ∇g - g ∇f` is `C^m` where `f` and `g`
  are `C^(m+1)`.
* `TauCeti.trace_fderiv_smul_gradient_sub_smul_gradient`: `div (f ∇g - g ∇f) = f Δg - g Δf`.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian
open scoped InnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Laplacian is the trace of the Hessian endomorphism.** For every scalar function `f` and
every point `x`, `Δ f x` is the trace of the derivative of the gradient of `f` at `x`. No
differentiability is needed: both sides use Mathlib's totalized Fréchet derivative. -/
theorem laplacian_eq_trace_iteratedGradientChain_one (f : E → ℝ) (x : E) :
    Δ f x = LinearMap.trace ℝ E (iteratedGradientChain f 1 x) := by
  set b := stdOrthonormalBasis ℝ E
  -- The derivative of the gradient is the Riesz representative of the second derivative.
  have hD :
      iteratedGradientChain f 1 x = continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x) := by
    -- `∇f = (toDual ℝ E).symm ∘ fderiv ℝ f`, and `continuousLinearMapOfBilin B` is
    -- `(toDual ℝ E).symm` composed with `B`.
    have hgrad : gradient f = (toDual ℝ E).symm.toContinuousLinearEquiv ∘ fderiv ℝ f := by
      funext y
      simp only [gradient, Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [iteratedGradientChain_succ, iteratedGradientChain_zero, hgrad, continuousLinearMapOfBilin,
      ContinuousLinearEquiv.comp_fderiv]
  rw [LinearMap.trace_eq_sum_inner _ b, laplacian_eq_iteratedFDeriv_orthonormalBasis f b, hD]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, ContinuousLinearMap.coe_coe, real_inner_comm,
    continuousLinearMapOfBilin_apply]
  simp

/-- **The Laplacian is the trace of the derivative of the gradient.** The form of
`TauCeti.laplacian_eq_trace_iteratedGradientChain_one` with the Hessian endomorphism written as
`fderiv ℝ (∇ f) x`; no differentiability is needed. -/
theorem laplacian_eq_trace_fderiv_gradient (f : E → ℝ) (x : E) :
    Δ f x = LinearMap.trace ℝ E (fderiv ℝ (∇ f) x : E →ₗ[ℝ] E) := by
  rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
    iteratedGradientChain_zero]

omit [FiniteDimensional ℝ E] in
/-- The field `f ∇g - g ∇f` of Green's second identity is `C^m` where `f` and `g` are `C^n`, for
`m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.smul_gradient_sub_smul_gradient [CompleteSpace E] {f g : E → ℝ} {x : E}
    {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun y ↦ f y • ∇ g y - g y • ∇ f y) x :=
  have hm : m ≤ n := le_self_add.trans hmn
  ((hf.of_le hm).smul (hg.gradient_right hmn)).sub ((hg.of_le hm).smul (hf.gradient_right hmn))

/-- **The divergence of the field of Green's second identity**: `div (f ∇g - g ∇f) = f Δg - g Δf`
at a point where `f` and `g` are `C²`. The divergence is the trace of the derivative. -/
theorem trace_fderiv_smul_gradient_sub_smul_gradient {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ f y • ∇ g y - g y • ∇ f y) x : E →ₗ[ℝ] E) =
      f x * Δ g x - g x * Δ f x := by
  have df := hf.differentiableAt two_ne_zero
  have dg := hg.differentiableAt two_ne_zero
  have dgf := (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have dgg := (hg.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_fun_sub (df.fun_smul dgg) (dg.fun_smul dgf), ContinuousLinearMap.toLinearMap_sub,
    map_sub, trace_fderiv_smul df dgg, trace_fderiv_smul dg dgf]
  simp only [← laplacian_eq_trace_fderiv_gradient, ← inner_gradient_left]
  -- The cross terms `⟪∇f, ∇g⟫` and `⟪∇g, ∇f⟫` cancel.
  linear_combination real_inner_comm (∇ g x) (∇ f x)

end TauCeti
