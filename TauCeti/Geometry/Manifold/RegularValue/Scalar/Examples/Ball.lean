/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Examples.Sphere

/-!
# Two smooth atlases on the closed unit ball

On the closed unit ball, `TauCeti.normSqSublevelDiffeomorphClosedBall` compares the
sublevel atlas of the squared norm with the inversion charts of `Metric.closedBall`
by the identity on points. On the boundary, this map agrees with the canonical
identifications of both boundaries with the unit sphere.
-/

public noncomputable section

open Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [hd : Fact (finrank ℝ E = n + 1)]

/-- The regular sublevel of the squared norm at one is diffeomorphic by the identity
to the closed unit ball with its inversion charts. -/
def normSqSublevelDiffeomorphClosedBall :
    letI := normSqSublevelChartedSpace one_pos hd.out
    {x : E | ‖x‖ ^ 2 ≤ 1} ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ closedBall (0 : E) 1 := by
  letI := normSqSublevelChartedSpace one_pos hd.out
  let e : {x : E | ‖x‖ ^ 2 ≤ 1} ≃ closedBall (0 : E) 1 :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [mem_ofPred_eq, mem_closedBall_zero_iff, sq_le_one_iff₀ (norm_nonneg _)]
  refine { e with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply contMDiff_iff_comp_subtypeVal_closedBall.mpr
    exact contMDiff_subtypeVal_scalarRegularSublevel (isRegularValue_norm_sq one_ne_zero)
      hd.out (by simp) (contDiff_norm_sq ℝ).contMDiff
  · apply contMDiffOn_univ.mp
    apply (contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
      (isRegularValue_norm_sq one_ne_zero) hd.out (by simp) (contDiff_norm_sq ℝ).contMDiff
      le_rfl).mp
    exact contMDiff_subtypeVal_closedBall.contMDiffOn

@[simp]
theorem coe_normSqSublevelDiffeomorphClosedBall_apply (x : {x : E | ‖x‖ ^ 2 ≤ 1}) :
    (normSqSublevelDiffeomorphClosedBall (n := n) x : E) = x := (rfl)

@[simp]
theorem coe_normSqSublevelDiffeomorphClosedBall_symm_apply (x : closedBall (0 : E) 1) :
    letI := normSqSublevelChartedSpace one_pos hd.out
    ((normSqSublevelDiffeomorphClosedBall (n := n)).symm x : E) = x := (rfl)

/-- The comparison of ball atlases intertwines their canonical boundary identifications
with the stereographic sphere. -/
theorem restrictBoundary_normSqSublevelDiffeomorphClosedBall :
    letI := normSqSublevelChartedSpace one_pos hd.out
    (normSqSublevelDiffeomorphClosedBall (E := E) (n := n)).restrictBoundary =
      normSqSublevelBoundaryDiffeomorphSphere.trans
        (sphereDiffeomorphBoundaryClosedBall.ofLE le_top) := by
  ext x
  simp

end TauCeti
