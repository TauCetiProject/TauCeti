/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Orientation.AlmostComplex
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving

/-!
# The tangent bundle of an oriented Riemannian surface as a Hermitian line

Let `V` be a smooth real vector bundle of rank two with fibre inner products and `J` a smooth
field of skew-adjoint complex structures on it. Every metric connection `∇` on `V` is unitary: `J`
is parallel. Indeed, for a local section `u` of unit length, `(u, J u)` is an orthonormal frame,
and differentiating `⟪u, u⟫ = 1`, `⟪J u, J u⟫ = 1` and `⟪u, J u⟫ = 0` gives
`∇ (J u) = -⟪∇ u, J u⟫ u = J (∇ u)`; the same holds for the unit section `J u`.

On an oriented Riemannian surface the rotation by a right angle in the positive direction is such
a field on the tangent bundle. So the tangent bundle with any metric connection, in particular the
Levi-Civita connection, is a Hermitian line, and its curvature form is `-K dA`, where `K` is the
Gaussian curvature, half the scalar curvature, and `dA` is the Riemannian area form. This is the
starting point of Chern's proof of the Gauss–Bonnet theorem.

## Main results

* `TauCeti.Manifold.Orientation.isHermitianLine_rightAngleAlmostComplexStructure`:
  the tangent bundle of an oriented Riemannian surface with a metric connection is a Hermitian line.
* `TauCeti.Manifold.Orientation.lineCurvatureForm_rightAngleAlmostComplexStructure`:
  its curvature form is `-(Scal / 2) dA`.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
-/

public section

open Bundle CovariantDerivative TauCeti
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **The tangent bundle of an oriented Riemannian surface is a Hermitian line.** With the
rotation by a right angle in the positive direction as complex structure, every metric connection
on the tangent bundle of an oriented Riemannian surface is unitary. -/
theorem isHermitianLine_rightAngleAlmostComplexStructure (o : Manifold.Orientation I M (Fin 2))
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov) :
    cov.IsHermitianLine o.rightAngleAlmostComplexStructure.toEndomorphism :=
  hcov.isHermitianLine o.card_eq.symm o.rightAngleAlmostComplexStructure.toEndomorphism.contMDiff
    o.inner_rightAngleAlmostComplexStructure_swap' o.rightAngleAlmostComplexStructure.apply_apply

variable [ContMDiffCovariantDerivative cov ∞]

/-- **The curvature form of an oriented Riemannian surface.** The curvature form of a metric
connection on the tangent bundle of an oriented Riemannian surface, for the complex structure given
by the rotation by a right angle, is `-(Scal / 2) dA`: minus the Gaussian curvature times the area
form. -/
theorem lineCurvatureForm_rightAngleAlmostComplexStructure (o : Manifold.Orientation I M (Fin 2))
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov) :
    cov.lineCurvatureForm o.rightAngleAlmostComplexStructure.toEndomorphism =
      fun x ↦ (-(cov.scalarCurvature x / 2)) • riemannianVolumeForm o x := by
  funext x
  ext v
  let := o.fact_finrank_tangentSpace x
  have hv : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  rw [← hv, smul_apply, smul_eq_mul]
  refine (o.isHermitianLine_rightAngleAlmostComplexStructure hcov).lineCurvatureForm_apply_eq
    fun w ↦ ?_
  rw [cov.curvatureTensor_eq_scalarCurvature_div_two_smul hcov (o.finrank_tangentSpace_eq x),
    neg_mul, neg_smul, mul_smul, ← smul_neg]
  congr 1
  refine ext_inner_right ℝ fun z ↦ ?_
  have hrot (a : TangentSpace I x) : o.rightAngleAlmostComplexStructure.toEndomorphism x a =
      (o.orientationAt x).rightAngleRotation a := o.rightAngleAlmostComplexStructure_apply x a
  rw [inner_neg_left, real_inner_smul_left, o.riemannianVolumeForm_eq_areaForm,
    hrot, (o.orientationAt x).inner_rightAngleRotation_left,
    (o.orientationAt x).areaForm_mul_areaForm, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left]
  ring

end TauCeti.Manifold.Orientation
