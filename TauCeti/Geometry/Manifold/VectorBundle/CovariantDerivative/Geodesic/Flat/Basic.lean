/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.IntegralCurve

/-!
# Geodesics of the flat connection on a normed space

The flat connection on a finite-dimensional real normed space `E` is the Fréchet derivative of
vector fields. Its geodesics include the affine lines, which are the integral curves of the constant
vector fields. It is the Levi-Civita connection of every constant metric on `E`, of any signature
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.eq_fderiv_of_forall_apply_eq`).
For its exponential map see
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Flat.Exponential`.

A covariant derivative has unspecified values on vector fields that are not differentiable, so
flatness is the hypothesis that `cov V x v = fderiv ℝ V x v` for `V` differentiable at `x`.

## Main results

* `CovariantDerivative.contMDiffCovariantDerivative_of_eq_fderiv`: the flat connection is of
  class `C^n` for every `n`.
* `CovariantDerivative.isGeodesicOn_add_smul_of_eq_fderiv`: affine lines are geodesics.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
-/

public section

open Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- **The flat connection on a normed space is of class `C^n`** for every `n`. -/
theorem contMDiffCovariantDerivative_of_eq_fderiv
    (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) (v : TangentSpace 𝓘(ℝ, E) x),
      DifferentiableAt ℝ V x → cov V x v = fderiv ℝ V x v) (n : ℕ∞ω) :
    ContMDiffCovariantDerivative cov n where
  contMDiff := ⟨fun {V} hV ↦ by
    have hV' : ContDiff ℝ (n + 1) V := contMDiff_vectorSpace_iff_contDiff.1 (contMDiffOn_univ.1 hV)
    have hcovV : cov V = fderiv ℝ V := funext fun x ↦ ContinuousLinearMap.ext fun v ↦
      hcov V x v (hV'.differentiable (by simp) x)
    refine contMDiffOn_univ.2 fun x ↦ (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
    refine (hV'.fderiv_right (m := n) le_rfl).contMDiff.contMDiffAt.congr_of_eventuallyEq
      (.of_forall fun y ↦ ?_)
    exact (inCoordinates_tangent_bundle_core_model_space (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      x y x y (cov V y :)).trans (congrFun hcovV y)⟩

variable [FiniteDimensional ℝ E]

/-- **Affine lines are geodesics** of the flat connection on a normed space. -/
theorem isGeodesicOn_add_smul_of_eq_fderiv
    (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) (v : TangentSpace 𝓘(ℝ, E) x),
      DifferentiableAt ℝ V x → cov V x v = fderiv ℝ V x v)
    (p v : E) : cov.IsGeodesicOn (fun t : ℝ ↦ p + t • v) univ := by
  let X : Π x : E, TangentSpace 𝓘(ℝ, E) x := fun _ ↦ v
  have hX : IsMIntegralCurveOn (fun t : ℝ ↦ p + t • v) X univ :=
    (isMIntegralCurve_translation v p).isMIntegralCurveOn univ
  refine isGeodesicOn_of_isMIntegralCurveOn hX uniqueDiffOn_univ
    (fun _ _ ↦ contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const) fun t _ ↦ ?_
  rw [hcov X _ _ (differentiableAt_const v)]
  exact congrArg (· v) (fderiv_const_apply (𝕜 := ℝ) (x := p + t • v) v)

end CovariantDerivative

end
