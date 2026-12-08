/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The divergence of an operator field

On a finite-dimensional real inner product space `E`, the divergence of an operator field
`σ : E → E →L[ℝ] E` at `x` is the trace `TauCeti.traceL (fderiv ℝ σ x) = ∑ᵢ (∂_{eᵢ} σ)(x) eᵢ` of
its derivative, for any orthonormal basis `eᵢ` (`ContinuousLinearMap.traceL_apply_eq_sum`). In
coordinates it is the row divergence `(Div σ)ᵢ = ∑ⱼ ∂ⱼ σᵢⱼ`, as in the momentum equation of a
continuum, `Div σ + f = 0`.

This file computes its components. Along a constant vector `a`, the divergence of `σ` is the
divergence `LinearMap.trace ℝ E (fderiv ℝ (fun y => σ(y)† a) x)` of the vector field `σ† a`
(`DifferentiableAt.inner_traceL_fderiv`). For a field of self-adjoint operators, such as a
stress, this is `(Div σ) · a = div (σ a)` (`DifferentiableAt.inner_traceL_fderiv_of_isSelfAdjoint`),
which lets a divergence theorem for vector fields be applied to `σ a`.
-/

public section

open ContinuousLinearMap TauCeti
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : E → E →L[ℝ] E} {x : E}

/-- For an operator field differentiable at `x`, the component of its divergence along a
constant vector `a` is the divergence of the vector field `σ† a`: `(Div σ) · a = div (σ† a)`. -/
theorem DifferentiableAt.inner_traceL_fderiv (hσ : DifferentiableAt ℝ σ x) (a : E) :
    ⟪traceL (fderiv ℝ σ x), a⟫_ℝ =
      LinearMap.trace ℝ E (fderiv ℝ (fun y => adjoint (σ y) a) x) := by
  -- Over `ℝ` the adjoint is the star operation, which Mathlib differentiates.
  have hderiv : HasFDerivAt (fun y => star (σ y) a)
      ((ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ (fun y => star (σ y)) x)) x :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x hσ.star.hasFDerivAt
  simp only [← star_eq_adjoint]
  rw [hderiv.fderiv, fderiv_star, traceL_apply, sum_inner,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  simp [star_eq_adjoint, adjoint_inner_right]

/-- For an operator field that is self-adjoint near `x` and differentiable at `x`, the component
of its divergence along a constant vector `a` is the divergence of the vector field `σ a`:
`(Div σ) · a = div (σ a)`. -/
theorem DifferentiableAt.inner_traceL_fderiv_of_isSelfAdjoint (hσ : DifferentiableAt ℝ σ x)
    (hsa : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (σ y)) (a : E) :
    ⟪traceL (fderiv ℝ σ x), a⟫_ℝ = LinearMap.trace ℝ E (fderiv ℝ (fun y => σ y a) x) := by
  have hadj : (fun y => σ y a) =ᶠ[𝓝 x] fun y => adjoint (σ y) a :=
    hsa.mono fun y hy => by simp only [← star_eq_adjoint, hy.star_eq]
  rw [hadj.fderiv_eq, hσ.inner_traceL_fderiv]
