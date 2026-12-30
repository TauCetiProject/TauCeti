/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Orientation.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Finrank

/-!
# Parallel orthogonal almost complex structures on surfaces

A metric connection on a surface preserves an orthogonal almost complex structure. The
covariant derivative of the structure is skew-adjoint and anticommutes with the structure.
Its pairing with a vector and that vector's quarter turn therefore vanishes, which determines
the skew pairing in dimension two. In particular the rotation by a right angle of an oriented
Riemannian surface is parallel
(`CovariantDerivative.IsMetricCompatible.hom_rightAngleAlmostComplexStructure_eq_zero`).
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative.IsMetricCompatible

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- In real dimension at most two, an orthogonal smooth almost complex structure is parallel
for any metric connection on the tangent bundle. -/
theorem hom_almostComplexStructure_eq_zero_of_finrank_le_two
    (hcov : IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (J : TauCeti.SmoothAlmostComplexStructure I M) (hdim : Module.finrank ℝ E ≤ 2)
    (hJ : ∀ x (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M) :
    cov.hom cov (fun y ↦ J.toEndomorphism y) x = 0 := by
  have hJ' (y : M) (u w : TangentSpace I y) :
      ⟪J.almostComplexStructureAt y u, J.almostComplexStructureAt y w⟫ = ⟪u, w⟫ := by
    simpa only [J.almostComplexStructureAt_apply] using hJ y u w
  have hskew (y : M) (u w : TangentSpace I y) : ⟪J y u, w⟫ = -⟪u, J y w⟫ := by
    simpa only [J.almostComplexStructureAt_apply, real_inner_comm u (J y w)] using
      (J.almostComplexStructureAt y).inner_apply_left_eq_neg_swap (hJ' y) u w
  have hdiff := (J.toEndomorphism.contMDiff x).mdifferentiableAt (by simp)
  ext v u
  simp only [zero_apply]
  let A := cov.hom cov (fun y ↦ J.toEndomorphism y) x v
  have hA (p q : TangentSpace I x) : ⟪A p, q⟫ = -⟪p, A q⟫ :=
    hcov.inner_hom_eq_neg hdiff (Filter.Eventually.of_forall hskew) v p q
  have hanti (p : TangentSpace I x) : A (J x p) + J x (A p) = 0 := by
    rw [show A (J x p) = -J x (A p) from cov.hom_apply_apply_anticomm hdiff J.square_neg v p,
      neg_add_cancel]
  let B := (innerₗ (TangentSpace I x)).compl₁₂ A.toLinearMap LinearMap.id
  have hB (p q : TangentSpace I x) : B p q = ⟪A p, q⟫ := by simp [B]
  have hzero : B = 0 := (J.almostComplexStructureAt x).bilin_eq_zero_of_finrank_le_two
    hdim (fun p ↦ (hB p p).trans (TauCeti.inner_apply_self_eq_zero_of_skew hA p))
    (fun p ↦ by
      rw [hB, J.almostComplexStructureAt_apply]
      exact TauCeti.inner_apply_apply_eq_zero_of_skew_anticommute hA (hskew x) hanti p)
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_zero_left, ← hB, hzero]
  simp

end CovariantDerivative.IsMetricCompatible

namespace CovariantDerivative.IsMetricCompatible

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

/-- **The rotation by a right angle of an oriented surface is parallel** for any metric connection
on the tangent bundle. -/
theorem hom_rightAngleAlmostComplexStructure_eq_zero
    (hcov : IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) :
    cov.hom cov (fun y ↦ o.rightAngleAlmostComplexStructure.toEndomorphism y) x = 0 :=
  hcov.hom_almostComplexStructure_eq_zero_of_finrank_le_two _ o.card_eq.symm.le
    o.inner_rightAngleAlmostComplexStructure x

end CovariantDerivative.IsMetricCompatible
