/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ExteriorSquare
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Nonnegative curvature operator of a Riemannian metric

A smooth metric has nonnegative curvature operator at a point when its native Levi-Civita
curvature endomorphism has nonnegative quadratic form on all bivectors. The endomorphism is
symmetric, so this condition is equivalent to `LinearMap.IsPositive`. This pointwise predicate
lets geometric hypotheses be shared across arbitrary metric families.

The curvature bilinear form and the metric on the exterior square have explicit formulas on
generating wedges.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- A metric has nonnegative curvature operator at `x` if its Levi-Civita curvature endomorphism
has nonnegative quadratic form on every bivector at `x`. -/
def HasNonnegativeCurvatureOperatorAt (x : M) : Prop :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
  ∀ z : ⋀[ℝ]^2 (TangentSpace I x),
    0 ≤ ⟪(leviCivitaConnection I M).curvatureEndomorphism
      (isMetricCompatible_leviCivitaConnection I) x z, z⟫

/-- Unfolding the metric-level nonnegative curvature-operator predicate exposes its quadratic
form condition on every bivector. -/
theorem hasNonnegativeCurvatureOperatorAt_iff (x : M) :
    g.HasNonnegativeCurvatureOperatorAt x ↔
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        ∀ z : ⋀[ℝ]^2 (TangentSpace I x),
          0 ≤ ⟪(leviCivitaConnection I M).curvatureEndomorphism
            (isMetricCompatible_leviCivitaConnection I) x z, z⟫) := by
  rfl

/-- The metric curvature condition is equivalent to positivity of its native Levi-Civita
curvature endomorphism, since that endomorphism is symmetric. -/
theorem hasNonnegativeCurvatureOperatorAt_iff_isPositive (x : M) :
    g.HasNonnegativeCurvatureOperatorAt x ↔
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        ((leviCivitaConnection I M).curvatureEndomorphism
          (isMetricCompatible_leviCivitaConnection I) x).IsPositive) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [LinearMap.isPositive_iff]
  exact ⟨fun h ↦ ⟨(leviCivitaConnection I M).isSymmetric_curvatureEndomorphism
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x, h⟩,
    fun h ↦ h.2⟩

/-- The bilinear form of the Levi-Civita curvature operator on the exterior square. -/
def curvatureOperatorForm (x : M) :
    LinearMap.BilinForm ℝ (⋀[ℝ]^2 (TangentSpace I x)) :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  (innerₗ (⋀[ℝ]^2 (TangentSpace I x))).comp
    ((leviCivitaConnection I M).curvatureEndomorphism (isMetricCompatible_leviCivitaConnection I) x)

/-- The inner product induced by the metric on the exterior square of the tangent space. -/
def bivectorInner (x : M) : LinearMap.BilinForm ℝ (⋀[ℝ]^2 (TangentSpace I x)) :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  innerₗ (⋀[ℝ]^2 (TangentSpace I x))

/-- Applying the curvature form to pure wedges gives the lowered curvature tensor. -/
theorem curvatureOperatorForm_ιMulti (x : M) (u v : Fin 2 → TangentSpace I x) :
    g.curvatureOperatorForm x (exteriorPower.ιMulti ℝ 2 u) (exteriorPower.ιMulti ℝ 2 v) =
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection I M).riemannCurvatureTensor x (u 0) (u 1) (v 1) (v 0) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [curvatureOperatorForm, LinearMap.comp_apply, innerₗ_apply_apply,
    inner_curvatureEndomorphism_ιMulti, riemannCurvatureTensor_apply]

/-- Nonnegative curvature operator is nonnegativity of the curvature form on the diagonal. -/
theorem hasNonnegativeCurvatureOperatorAt_iff_curvatureOperatorForm (x : M) :
    g.HasNonnegativeCurvatureOperatorAt x ↔ ∀ z, 0 ≤ g.curvatureOperatorForm x z z := by
  simp only [hasNonnegativeCurvatureOperatorAt_iff, curvatureOperatorForm, LinearMap.comp_apply,
    innerₗ_apply_apply]

omit [T2Space M] in
/-- The diagonal of the exterior-square metric is nonnegative. -/
theorem bivectorInner_self_nonneg (x : M) (z : ⋀[ℝ]^2 (TangentSpace I x)) :
    0 ≤ g.bivectorInner x z z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact real_inner_self_nonneg

omit [T2Space M] in
/-- On generating wedges, the exterior-square metric is the determinant of the pairings. -/
@[simp]
theorem bivectorInner_ιMulti_two (x : M) (u v w z : TangentSpace I x) :
    g.bivectorInner x (exteriorPower.ιMulti ℝ 2 ![u, v]) (exteriorPower.ιMulti ℝ 2 ![w, z]) =
      g.inner x u w * g.inner x v z - g.inner x u z * g.inner x v w := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simpa only [bivectorInner, innerₗ_apply_apply, inner_riemannianBundle] using
    exteriorPower.inner_ιMulti_two u v w z

variable {g} in
/-- A constant-curvature metric has curvature form equal to its exterior-square metric
multiplied by the curvature parameter. -/
theorem curvatureOperatorForm_eq_smul_bivectorInner_of_isConstantCurvatureTensor {k : ℝ}
    (hk : g.IsConstantCurvatureTensor k) (x : M) :
    g.curvatureOperatorForm x = k • g.bivectorInner x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine exteriorPower.linearMap_ext_ιMulti_two fun u v ↦
    exteriorPower.linearMap_ext_ιMulti_two fun w z ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [bivectorInner_ιMulti_two, curvatureOperatorForm_ιMulti, riemannCurvatureTensor_apply,
    hk.curvatureTensor_eq _ k x]
  simp only [real_inner_smul_left, inner_sub_left]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_riemannianBundle]
  ring

end Bundle.ContMDiffRiemannianMetric
