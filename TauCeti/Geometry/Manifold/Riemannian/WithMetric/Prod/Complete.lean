/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Prod.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.InnerProductSpace
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Completeness of Riemannian products

The intrinsic extended distance on a Riemannian product lies between the maximum and the sum
of the two factor distances. Thus completeness of the factors gives completeness of the product.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold
open scoped ContDiff ENNReal Manifold NNReal TauCeti

namespace TauCeti.WithMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [T3Space N] [ChartedSpace K N] [IsManifold J 1 N] {r : ℕ∞ω}
  (g₁ : ContMDiffRiemannianMetric I r E (TangentSpace I : M → Type _))
  (g₂ : ContMDiffRiemannianMetric J r F (TangentSpace J : N → Type _))

/-- A product of intrinsically complete Riemannian metrics is intrinsically complete. -/
theorem completeSpace_prodTangentSpace :
    letI : EMetricSpace (WithMetric g₁) := .ofRiemannianMetric I _
    letI : EMetricSpace (WithMetric g₂) := .ofRiemannianMetric J _
    letI : EMetricSpace (WithMetric (g₁.prodTangentSpace g₂)) :=
      .ofRiemannianMetric (I.prod J) _
    CompleteSpace (WithMetric g₁) → CompleteSpace (WithMetric g₂) →
      CompleteSpace (WithMetric (g₁.prodTangentSpace g₂)) := by
  let _ : EMetricSpace (WithMetric g₁) := .ofRiemannianMetric I _
  let _ : EMetricSpace (WithMetric g₂) := .ofRiemannianMetric J _
  let _ : EMetricSpace (WithMetric (g₁.prodTangentSpace g₂)) := .ofRiemannianMetric (I.prod J) _
  intro h₁ h₂
  let e := prodTangentSpaceIsometry g₁ g₂
  have hprod (p q : WithMetric (g₁.prodTangentSpace g₂)) :
      riemannianEDist (I.prod J) (e p) (e q) = edist p q :=
    (e.riemannianEDist_eq p q).trans (IsRiemannianManifold.out (I := I.prod J) p q).symm
  have hlip : LipschitzWith 1 e := by
    intro p q
    rw [ENNReal.coe_one, one_mul, ← hprod]
    exact Manifold.edist_prod_le_riemannianEDist (I := I) (J := J) (e p) (e q)
  have hanti : AntilipschitzWith 2 e := by
    intro p q
    rw [← hprod, ENNReal.coe_ofNat]
    exact Manifold.riemannianEDist_prod_le_two_mul_edist (I := I) (J := J) (e p) (e q)
  exact ((hanti.isUniformInducing hlip.uniformContinuous).completeSpace_congr e.surjective).2
    inferInstance

section Cylinder

variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Taking the product with the standard real line preserves intrinsic completeness. -/
theorem completeSpace_cylinder
    (g : ContMDiffRiemannianMetric I ∞ V (TangentSpace I : M → Type _)) :
    letI : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    letI : EMetricSpace (WithMetric g.cylinder) := .ofRiemannianMetric (I.prod 𝓘(ℝ)) _
    CompleteSpace (WithMetric g) → CompleteSpace (WithMetric g.cylinder) := by
  rw [ContMDiffRiemannianMetric.cylinder_eq_prodTangentSpace]
  intro hg
  exact completeSpace_prodTangentSpace _ _ hg
    (completeSpace_riemannianMetricVectorSpace_ofLE le_top)

end Cylinder

end TauCeti.WithMetric
