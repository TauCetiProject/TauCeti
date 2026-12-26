/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Normal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Flat.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace

/-!
# The exponential map of the flat connection on a normed space

For a connection on a finite-dimensional real normed space `E` which is the Fréchet derivative on
differentiable vector fields, the exponential map is `exp_p v = p + v`, defined everywhere, and all
of `T_p E` is a normal domain at `p`, with logarithm `log_p x = x - p` and position vector field
`x ↦ x - p`. No metric is involved; every constant metric on `E` has such a Levi-Civita connection.

## Main results

For a connection `cov` with `cov V x v = fderiv ℝ V x v` whenever `V` is differentiable at `x`:

* `CovariantDerivative.expDomain_eq_univ_of_eq_fderiv` and
  `CovariantDerivative.exp_eq_add_of_eq_fderiv`: `exp_p v = p + v`, for every `v`.
* `CovariantDerivative.mfderivExp_apply_of_eq_fderiv` and
  `CovariantDerivative.isInvertible_mfderivExp_of_eq_fderiv`: `d(exp_p)_v` is the identity.
* `CovariantDerivative.isNormalDomain_univ_of_eq_fderiv`: the whole tangent space is a normal
  domain.
* `CovariantDerivative.log_eq_sub_of_eq_fderiv` and
  `CovariantDerivative.positionField_eq_sub_of_eq_fderiv`: the logarithm and the position vector
  field.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
-/

public section

open Set TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)}
  (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) (v : TangentSpace 𝓘(ℝ, E) x),
    DifferentiableAt ℝ V x → cov V x v = fderiv ℝ V x v)

include hcov

/-- The exponential map of the flat connection is defined on every tangent vector. -/
theorem expDomain_eq_univ_of_eq_fderiv (p : E) : cov.expDomain p = univ := by
  refine eq_univ_of_forall fun v ↦ cov.mem_expDomain_iff.2 ?_
  rw [(isGeodesicOn_add_smul_of_eq_fderiv hcov p v).geodesicInterval_eq_univ
    (curveVelocityLift_add_smul_zero p v)]
  exact mem_univ _

/-- **The exponential map of the flat connection is translation**: `exp_p v = p + v`. -/
theorem exp_eq_add_of_eq_fderiv (p v : E) : cov.exp p v = p + v := by
  have := contMDiffCovariantDerivative_of_eq_fderiv hcov 1
  have hgeo := (isGeodesicOn_add_smul_of_eq_fderiv hcov p v).maximalGeodesic_eq
    (curveVelocityLift_add_smul_zero p v)
  exact (cov.exp_def p v).trans <| (congrFun hgeo 1).trans (congrArg (p + ·) (one_smul ℝ v))

/-- The differential of the exponential map of the flat connection is the identity. -/
theorem mfderivExp_apply_of_eq_fderiv (p v w : E) : (cov.mfderivExp p v w : E) = w := by
  have := contMDiffCovariantDerivative_of_eq_fderiv hcov 1
  have hexp : (fun w : E ↦ cov.exp p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm w)) = (p + ·) :=
    funext fun w ↦ exp_eq_add_of_eq_fderiv hcov p _
  let L := tangentSpaceCastModel 𝓘(ℝ, E) p
  have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (p + ·) (L v) (.id ℝ E) :=
    ((hasFDerivAt_id (L v)).const_add p).hasMFDerivAt
  rw [← hexp] at hd
  -- `mfderivExp_apply` evaluates the derivative at `L v` on `L w`; the last step is `L w = w`, as
  -- `tangentSpaceCastModel` is the identity on a model space.
  exact ((cov.mfderivExp_apply p v w).trans (DFunLike.congr_fun hd.mfderiv (L w))).trans
    (rfl : L w = w)

/-- The differential of the exponential map of the flat connection is invertible everywhere. -/
theorem isInvertible_mfderivExp_of_eq_fderiv (p v : E) : (cov.mfderivExp p v).IsInvertible :=
  -- All tangent spaces of `E` are `E`.
  ⟨(ContinuousLinearEquiv.refl ℝ E :),
    ContinuousLinearMap.ext fun w ↦ (mfderivExp_apply_of_eq_fderiv hcov p v w).symm⟩

/-- **The whole tangent space is a normal domain** of the flat connection. -/
theorem isNormalDomain_univ_of_eq_fderiv (p : E) : cov.IsNormalDomain p univ := by
  have := contMDiffCovariantDerivative_of_eq_fderiv hcov 1
  refine isNormalDomain_of_isInvertible_mfderivExp isOpen_univ (mem_univ _) (starConvex_univ _)
    (expDomain_eq_univ_of_eq_fderiv hcov p).ge (fun v _ w _ hvw ↦ ?_)
    fun v _ ↦ isInvertible_mfderivExp_of_eq_fderiv hcov p v
  exact add_left_cancel (G := E)
    ((exp_eq_add_of_eq_fderiv hcov p v).symm.trans (hvw.trans (exp_eq_add_of_eq_fderiv hcov p w)))

/-- The logarithm of the flat connection is `log_p x = x - p`. -/
theorem log_eq_sub_of_eq_fderiv (p x : E) : (cov.log p univ x : E) = x - p := by
  have := contMDiffCovariantDerivative_of_eq_fderiv hcov 1
  have hx : cov.exp p (x - p : E) = x :=
    (exp_eq_add_of_eq_fderiv hcov p _).trans (add_sub_cancel p x)
  have hlog := (isNormalDomain_univ_of_eq_fderiv hcov p).log_exp (mem_univ (x - p : E))
  rwa [hx] at hlog

/-- The position vector field of the flat connection at `p` is `x ↦ x - p`. -/
theorem positionField_eq_sub_of_eq_fderiv (p x : E) : (cov.positionField p univ x : E) = x - p := by
  have := contMDiffCovariantDerivative_of_eq_fderiv hcov 1
  have hx : cov.exp p (x - p : E) = x :=
    (exp_eq_add_of_eq_fderiv hcov p _).trans (add_sub_cancel p x)
  have hpos := (isNormalDomain_univ_of_eq_fderiv hcov p).positionField_exp (mem_univ (x - p : E))
  have hval := (congrArg (fun a : TangentSpace 𝓘(ℝ, E) _ ↦ (a : E)) hpos).trans
    (mfderivExp_apply_of_eq_fderiv hcov p (x - p : E) (x - p : E))
  rwa [hx] at hval

end CovariantDerivative

end
