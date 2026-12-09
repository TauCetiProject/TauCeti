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
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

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

* `CovariantDerivative.IsMetricCompatible.isHermitianLine`: a metric connection on a bundle of
  rank two with a smooth field of skew-adjoint complex structures is a Hermitian line.
* `TauCeti.Manifold.Orientation.isHermitianLine_rightAngleAlmostComplexStructure`:
  the tangent bundle of an oriented Riemannian surface with a metric connection is a Hermitian line.
* `TauCeti.Manifold.Orientation.lineCurvatureForm_rightAngleAlmostComplexStructure`:
  its curvature form is `-(Scal / 2) dA`.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
-/

public section

open Bundle CovariantDerivative Filter Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- For a metric connection on a bundle of rank two with a field `J` of skew-adjoint complex
structures, `∇_v (J u) = J ∇_v u` at a point near which the section `u` has unit length. -/
private theorem IsMetricCompatible.apply_comm_of_norm_eq_one (hcov : cov.IsMetricCompatible)
    (hF : finrank ℝ F = 2)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hskew : ∀ x (a b : V x), ⟪J x a, b⟫_ℝ = -⟪a, J x b⟫_ℝ)
    (hsq : ∀ x (a : V x), J x (J x a) = -a) {u : Π x : M, V x} {x : M}
    (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (v : TangentSpace I x) :
    cov (fun y ↦ J y (u y)) x v = J x (cov u x v) := by
  have hJu : MDiffAt (T% fun y ↦ J y (u y)) x :=
    ((hJ x).mdifferentiableAt (by simp)).clm_bundle_apply hu
  have hfib : finrank ℝ (V x) = 2 := ((trivializationAt F V x).linearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt F V x)).finrank_eq.trans hF
  have hon := orthonormal_self_apply_of_skew_of_sq_neg_id (hskew x) (hsq x) hu₁.self_of_nhds
  have h₁ : ⟪cov u x v, u x⟫_ℝ = 0 :=
    hcov.inner_apply_self_eq_zero_of_eventuallyEq_const hu (c := 1)
      (hu₁.mono fun y hy ↦ by simp [hy]) v
  have h₂ : ⟪cov (fun y ↦ J y (u y)) x v, J x (u x)⟫_ℝ = 0 :=
    hcov.inner_apply_self_eq_zero_of_eventuallyEq_const hJu (c := 1)
      (hu₁.mono fun y hy ↦ by
        simp [norm_apply_of_skew_of_sq_neg_id (hskew y) (hsq y), hy]) v
  have h₃ : ⟪cov u x v, J x (u x)⟫_ℝ + ⟪u x, cov (fun y ↦ J y (u y)) x v⟫_ℝ = 0 :=
    hcov.inner_apply_add_inner_apply_eq_zero_of_eventuallyEq_const hu hJu (c := 0)
      (.of_forall fun y ↦ inner_self_apply_eq_zero_of_skew (hskew y) (u y)) v
  have k₁ : ⟪u x, J x (cov u x v)⟫_ℝ = -⟪J x (u x), cov u x v⟫_ℝ := by rw [hskew, neg_neg]
  have k₂ : ⟪J x (u x), J x (cov u x v)⟫_ℝ = ⟪u x, cov u x v⟫_ℝ := by
    rw [hskew, hsq, inner_neg_right, neg_neg]
  have e₁ : ⟪u x, cov (fun y ↦ J y (u y)) x v - J x (cov u x v)⟫_ℝ = 0 := by
    rw [inner_sub_right, k₁]
    linarith [real_inner_comm (J x (u x)) (cov u x v)]
  have e₂ : ⟪J x (u x), cov (fun y ↦ J y (u y)) x v - J x (cov u x v)⟫_ℝ = 0 := by
    rw [inner_sub_right, k₂]
    linarith [real_inner_comm (J x (u x)) (cov (fun y ↦ J y (u y)) x v),
      real_inner_comm (u x) (cov u x v)]
  rw [← sub_eq_zero, hon.eq_inner_smul_add_inner_smul hfib
    (cov (fun y ↦ J y (u y)) x v - J x (cov u x v)), e₁, e₂, zero_smul, zero_smul, add_zero]

/-- **A metric connection on an oriented plane bundle is unitary.** A smooth real vector bundle of
rank two with fibre inner products, a smooth field `J` of skew-adjoint complex structures and a
metric connection `∇` form a Hermitian line: `J` is parallel for `∇`. -/
theorem IsMetricCompatible.isHermitianLine (hcov : cov.IsMetricCompatible)
    (hF : finrank ℝ F = 2)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hskew : ∀ x (a b : V x), ⟪J x a, b⟫_ℝ = -⟪a, J x b⟫_ℝ)
    (hsq : ∀ x (a : V x), J x (J x a) = -a) : cov.IsHermitianLine J where
  finrank_eq_two := hF
  isMetricCompatible := hcov
  contMDiff := hJ
  inner_apply_left := hskew
  apply_apply := hsq
  hom_eq_zero x := by
    obtain ⟨e, he, U, hU, hxU, he₁⟩ :=
      VectorBundle.exists_contMDiff_section_norm_eq_one I F V (by rw [hF]; norm_num) x
    have hJd := (hJ x).mdifferentiableAt (by simp)
    have hed : MDiffAt (T% e) x := he.mdifferentiableAt (by simp)
    have hJe : MDiffAt (T% fun y ↦ J y (e y)) x := hJd.clm_bundle_apply hed
    have he₁' : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1 := eventually_of_mem (hU.mem_nhds hxU) he₁
    have hJe₁ : ∀ᶠ y in 𝓝 x, ‖J y (e y)‖ = 1 := he₁'.mono fun y hy ↦
      (norm_apply_of_skew_of_sq_neg_id (hskew y) (hsq y) _).trans hy
    have hfib : finrank ℝ (V x) = 2 := ((trivializationAt F V x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt F V x)).finrank_eq.trans hF
    have h₁ := hom_apply cov cov hJd hed
    have h₂ := hom_apply cov cov hJd hJe
    ext v w
    rw [(orthonormal_self_apply_of_skew_of_sq_neg_id (hskew x) (hsq x)
      (he₁ x hxU)).eq_inner_smul_add_inner_smul hfib w]
    simp only [map_add, map_smul, h₁, h₂,
      hcov.apply_comm_of_norm_eq_one hF hJ hskew hsq hed he₁',
      hcov.apply_comm_of_norm_eq_one hF hJ hskew hsq hJe hJe₁, sub_self, smul_zero, add_zero,
      zero_apply]

end CovariantDerivative

namespace TauCeti.Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The rotation by a right angle on an oriented Riemannian surface is skew-adjoint. -/
theorem inner_rightAngleAlmostComplexStructure_left (o : Manifold.Orientation I M (Fin 2)) (x : M)
    (a b : TangentSpace I x) :
    ⟪o.rightAngleAlmostComplexStructure x a, b⟫_ℝ =
      -⟪a, o.rightAngleAlmostComplexStructure x b⟫_ℝ := by
  let := o.fact_finrank_tangentSpace x
  rw [o.rightAngleAlmostComplexStructure_apply, o.rightAngleAlmostComplexStructure_apply]
  exact (o.orientationAt x).inner_rightAngleRotation_swap' a b

/-- The pairing of the rotated vector `J a` with `b` is the oriented area of `(a, b)`. -/
theorem inner_rightAngleAlmostComplexStructure_eq_riemannianVolumeForm
    (o : Manifold.Orientation I M (Fin 2))
    (x : M) (a b : TangentSpace I x) :
    ⟪o.rightAngleAlmostComplexStructure x a, b⟫_ℝ = riemannianVolumeForm o x ![a, b] := by
  let := o.fact_finrank_tangentSpace x
  rw [o.riemannianVolumeForm_eq_areaForm, o.rightAngleAlmostComplexStructure_apply]
  exact (o.orientationAt x).inner_rightAngleRotation_left a b

variable {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **The tangent bundle of an oriented Riemannian surface is a Hermitian line.** With the
rotation by a right angle in the positive direction as complex structure, every metric connection
on the tangent bundle of an oriented Riemannian surface is unitary. -/
theorem isHermitianLine_rightAngleAlmostComplexStructure (o : Manifold.Orientation I M (Fin 2))
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov) :
    cov.IsHermitianLine o.rightAngleAlmostComplexStructure.toEndomorphism :=
  hcov.isHermitianLine o.card_eq.symm o.rightAngleAlmostComplexStructure.toEndomorphism.contMDiff
    o.inner_rightAngleAlmostComplexStructure_left o.rightAngleAlmostComplexStructure.apply_apply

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
