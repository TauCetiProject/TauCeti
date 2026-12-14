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
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Adjoint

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

The divergence is covariant under a rigid motion `T x = O x + c` with `O` a linear isometric
equivalence: the operator field `y ↦ O σ(O⁻¹ (y - c)) O⁻¹` has divergence `O (Div σ)(x)` at `T x`,
with no regularity assumption on `σ` (`LinearIsometryEquiv.traceL_fderiv_rigidMotion`). Likewise
a vector field `u` transported to `y ↦ O u(O⁻¹ (y - c))` has derivative `O Du(x) O⁻¹` at `T x`
(`LinearIsometryEquiv.fderiv_rigidMotion`) and the same divergence `div u (x)`
(`LinearIsometryEquiv.trace_fderiv_rigidMotion`).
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
  have hderiv : HasFDerivAt (fun y => adjoint (σ y) a)
      ((ContinuousLinearMap.apply ℝ E a).comp (adjointRealCLM.comp (fderiv ℝ σ x))) x :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x hσ.hasFDerivAt.clm_adjoint
  rw [hderiv.fderiv, traceL_apply, sum_inner,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  simp [adjoint_inner_right]

/-- For an operator field that is self-adjoint near `x` and differentiable at `x`, the component
of its divergence along a constant vector `a` is the divergence of the vector field `σ a`:
`(Div σ) · a = div (σ a)`. -/
theorem DifferentiableAt.inner_traceL_fderiv_of_isSelfAdjoint (hσ : DifferentiableAt ℝ σ x)
    (hsa : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (σ y)) (a : E) :
    ⟪traceL (fderiv ℝ σ x), a⟫_ℝ = LinearMap.trace ℝ E (fderiv ℝ (fun y => σ y a) x) := by
  have hadj : (fun y => σ y a) =ᶠ[𝓝 x] fun y => adjoint (σ y) a :=
    hsa.mono fun y hy => by simp only [← star_eq_adjoint, hy.star_eq]
  rw [hadj.fderiv_eq, hσ.inner_traceL_fderiv]

/-- **Covariance of the divergence of an operator field.** For a linear isometric equivalence `O`
between finite-dimensional spaces, the transported field `y ↦ O σ(O⁻¹ (y - c)) O⁻¹` has divergence
`O (TauCeti.traceL (fderiv ℝ σ x))` at `O x + c`. No regularity of `σ` is needed. -/
theorem LinearIsometryEquiv.traceL_fderiv_rigidMotion {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (O : E ≃ₗᵢ[ℝ] F) (σ : E → E →L[ℝ] E) (c : F)
    (x : E) :
    traceL (fderiv ℝ (fun y => O.conjStarAlgEquiv (σ (O.symm (y - c)))) (O x + c)) =
      O (traceL (fderiv ℝ σ x)) := by
  let e := O.toContinuousLinearEquiv
  have hσ : (fun y => O.conjStarAlgEquiv (σ (O.symm (y - c)))) =
      fun y => e.arrowCongr e (σ (e.symm (y - c))) := by
    funext y
    ext ν
    simp [e]
  have h := e.fderiv_comp_comp_symm_sub (e.arrowCongr e) σ c x
  simp only [e, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  -- Compute both traces as sums over an orthonormal basis `b` and its image under `O⁻¹`.
  let b := stdOrthonormalBasis ℝ F
  rw [hσ, h, ContinuousLinearMap.traceL_apply_eq_sum _ b,
    ContinuousLinearMap.traceL_apply_eq_sum _ (b.map O.symm), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

section RigidMotion

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G]

/-- **Covariance of the derivative under a rigid motion.** For a linear isometric equivalence `O`,
the transported field `y ↦ O u(O⁻¹ (y - c))` has derivative `O Du(x) O⁻¹` at `O x + c`. No
regularity of `u` is needed. -/
theorem LinearIsometryEquiv.fderiv_rigidMotion [CompleteSpace F] [CompleteSpace G]
    (O : F ≃ₗᵢ[ℝ] G) (u : F → F) (c : G) (x : F) :
    fderiv ℝ (fun y => O (u (O.symm (y - c)))) (O x + c) = O.conjStarAlgEquiv (fderiv ℝ u x) := by
  have h := O.toContinuousLinearEquiv.fderiv_comp_comp_symm_sub O.toContinuousLinearEquiv u c x
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm] at h
  rw [h, LinearIsometryEquiv.conjStarAlgEquiv_apply]

/-- **Invariance of the divergence under a rigid motion.** For a linear isometric equivalence `O`,
the transported field `y ↦ O u(O⁻¹ (y - c))` has divergence `div u (x)` at `O x + c`. No
regularity of `u` is needed. -/
theorem LinearIsometryEquiv.trace_fderiv_rigidMotion (O : F ≃ₗᵢ[ℝ] G) (u : F → F) (c : G)
    (x : F) :
    LinearMap.trace ℝ G (fderiv ℝ (fun y => O (u (O.symm (y - c)))) (O x + c)) =
      LinearMap.trace ℝ F (fderiv ℝ u x) := by
  have h := O.toContinuousLinearEquiv.fderiv_comp_comp_symm_sub O.toContinuousLinearEquiv u c x
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm] at h
  have hconj : (fderiv ℝ (fun y => O (u (O.symm (y - c)))) (O x + c) : G →ₗ[ℝ] G) =
      O.toLinearEquiv.conj (fderiv ℝ u x) := by
    rw [h]
    ext v
    simp [LinearEquiv.conj_apply]
  rw [hconj, LinearMap.trace_conj']

end RigidMotion
