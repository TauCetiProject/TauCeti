/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# A divergence-free field built from first derivatives

Let `f` be a scalar function on a finite-dimensional space, and let `v` and `w` be two fixed
vectors. At a point where the derivative of `f` is differentiable, the vector field
`y ↦ Df(y) w • v - Df(y) v • w` has divergence `D²f(v, w) - D²f(w, v)`, the divergence being the
trace of the derivative. It therefore vanishes where the second derivative of `f` is moreover
symmetric. On an infinite-dimensional space the trace `LinearMap.trace` is zero by convention, so
that the statement below holds there for that reason alone, and the formula for the divergence has
no content. For two vectors `eⱼ`, `eₖ` of an orthonormal basis this is the field
`∂ₖf eⱼ - ∂ⱼf eₖ`, whose flux through a hypersurface with unit normal `ν` is the integral of the
tangential derivative `νⱼ ∂ₖf - νₖ ∂ⱼf`.

## Main results

* `IsSymmSndFDerivAt.trace_fderiv_smul_sub_smul_eq_zero`: the divergence of
  `y ↦ Df(y) w • v - Df(y) v • w` vanishes at a point where the derivative of `f` is
  differentiable and its second derivative is symmetric.
-/

public section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The field `Df w • v - Df v • w` is divergence-free.** If the derivative of the scalar
function `f` is differentiable at `x` and the second derivative of `f` at `x` is symmetric, then
for all vectors `v` and `w` the divergence `tr (D ·)` of `y ↦ Df(y) w • v - Df(y) v • w` vanishes
at `x`. In infinite dimensions the trace is zero by convention. -/
theorem IsSymmSndFDerivAt.trace_fderiv_smul_sub_smul_eq_zero {f : E → 𝕜} {x : E}
    (hs : IsSymmSndFDerivAt 𝕜 f x) (hf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (v w : E) :
    LinearMap.trace 𝕜 E
      (fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y w • v - fderiv 𝕜 f y v • w) x : E →ₗ[𝕜] E) = 0 := by
  by_cases hE : Module.Finite 𝕜 E
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hE, LinearMap.zero_apply]
  have h (u : E) : DifferentiableAt 𝕜 (fun y ↦ fderiv 𝕜 f y u) x :=
    hf.clm_apply (differentiableAt_const u)
  rw [fderiv_fun_sub ((h w).smul_const v) ((h v).smul_const w), fderiv_smul_const (h w),
    fderiv_smul_const (h v)]
  simp [LinearMap.trace_smulRight, TauCeti.fderiv_clm_apply_const_apply hf, hs.eq v w]
