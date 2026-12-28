/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator.Prod
public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator.Rescale
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Prod.Complete

/-!
# Completeness and nonnegative curvature of shrinking cylinder slices

Every slice of the round shrinking cylinder is complete and has nonnegative curvature
operator, including the unit round cylinder used at and after extinction.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Bundle.ContMDiffRiemannianMetric Metric Module
open scoped ContDiff Manifold TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "S" => sphere (0 : E) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

/-- Each cylinder slice, including the convention at and after extinction, is complete. -/
theorem completeSpace_shrinkingCylinderMetric (hn : 2 ≤ n) (t : ℝ) :
    letI : EMetricSpace (WithMetric (shrinkingCylinderMetric (E := E) hn t)) :=
      .ofRiemannianMetric P _
    CompleteSpace (WithMetric (shrinkingCylinderMetric (E := E) hn t)) := by
  let _ : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  rcases lt_or_ge t 1 with ht | ht
  · rw [shrinkingCylinderMetric_eq_rescale_cylinder hn ht]
    exact WithMetric.completeSpace_cylinder _ inferInstance
  · rw [shrinkingCylinderMetric_of_one_le hn ht]
    exact WithMetric.completeSpace_cylinder _ inferInstance

/-- Each cylinder slice has nonnegative curvature operator. -/
theorem hasNonnegativeCurvatureOperatorAt_shrinkingCylinderMetric (hn : 2 ≤ n)
    (t : ℝ) (p : S × ℝ) :
    (shrinkingCylinderMetric (E := E) hn t).HasNonnegativeCurvatureOperatorAt p := by
  have hRound := hasNonnegativeCurvatureOperatorAt_of_isConstantCurvatureTensor
    (isConstantCurvatureTensor_sphereRoundMetric_ofLE (n := n)) zero_le_one p.1
  rcases lt_or_ge t 1 with ht | ht
  · rw [shrinkingCylinderMetric_eq_rescale_cylinder hn ht]
    exact hasNonnegativeCurvatureOperatorAt_cylinder _
      ((hasNonnegativeCurvatureOperatorAt_rescale_const_iff _
        (two_mul_sub_one_mul_one_sub_pos hn ht) p.1).2 hRound)
  · rw [shrinkingCylinderMetric_of_one_le hn ht]
    exact hasNonnegativeCurvatureOperatorAt_cylinder _ hRound

end TauCeti
