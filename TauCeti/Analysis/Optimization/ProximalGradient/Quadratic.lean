/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.ProximalGradient
public import TauCeti.Analysis.Optimization.ProximalMap.SoftThreshold
public import TauCeti.Analysis.Optimization.LeastSquares

/-!
# Explicit proximal gradient steps for quadratic objectives

For a least-squares loss, proximal gradient descent with an ℓ¹ penalty is the iterative
shrinkage-thresholding algorithm (ISTA). For the half squared distance to a point, a unit
projected gradient step lands at the metric projection of that point, independently of the
initial point.
-/

public section

namespace TauCeti

open Set Metric
open scoped Gradient

/-- The ISTA step for a least-squares loss with an ℓ¹ penalty is soft thresholding of the
gradient step, with the gradient written using the adjoint of the linear operator. -/
theorem proxGradientStep_leastSquares_l1 {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) {lam η : ℝ} (hlam : 0 ≤ lam)
    (hη : 0 < η) (x : EuclideanSpace ℝ ι) :
    proxGradientStep (fun y ↦ ‖A y - b‖ ^ 2 / 2)
      (fun y : EuclideanSpace ℝ ι ↦ ((lam * ∑ j, |y j| : ℝ) : EReal)) η x =
      softThresholdVec (η * lam) (x - η • A.adjoint (A x - b)) := by
  rw [proxGradientStep_def, (A.hasGradientAt_leastSquares b x).gradient,
    prox_mul_sum_abs hlam hη]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- With a half squared distance loss, the unit projected gradient step is the metric
projection of the center, regardless of the starting point. -/
theorem proxGradientStep_norm_sub_sq_div_two_constraintIndicator
    {C : Set E} (hne : C.Nonempty) (hc : IsComplete C) (hC : Convex ℝ C) (c x : E) :
    proxGradientStep (fun y ↦ ‖y - c‖ ^ 2 / 2) (constraintIndicator C) 1 x =
      metricProj C c := by
  have hg : HasGradientAt (fun y : E ↦ ‖y - c‖ ^ 2 / 2) (x - c) x := by
    simpa using ((ContinuousLinearMap.id ℝ E).hasGradientAt_leastSquares c x)
  rw [proxGradientStep_constraintIndicator _ hne hc hC one_pos,
    Function.comp_apply, gradientStep_def, hg.gradient, one_smul, sub_sub_cancel]

/-- The unit projected gradient step for a half squared distance is feasible and minimizes
that loss over the constraint set. -/
theorem proxGradientStep_norm_sub_sq_div_two_mem_and_isMinOn
    {C : Set E} (hne : C.Nonempty) (hc : IsComplete C) (hC : Convex ℝ C) (c x : E) :
    let p := proxGradientStep (fun y ↦ ‖y - c‖ ^ 2 / 2) (constraintIndicator C) 1 x
    p ∈ C ∧ IsMinOn (fun y ↦ ‖y - c‖ ^ 2 / 2) C p := by
  dsimp only
  rw [proxGradientStep_norm_sub_sq_div_two_constraintIndicator hne hc hC]
  have hp := metricProj_mem hne hc hC c
  refine ⟨hp, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  have h := (isMinOn_norm_sub_iff_metricProj_eq hc hC hp).2 rfl
  have hle := isMinOn_iff.mp h y hy
  rw [norm_sub_rev c (metricProj C c), norm_sub_rev c y] at hle
  gcongr

/-- For a unit ball and a center of norm two, the step lands at half the center,
independently of the initial point. -/
example (c x : E) (hc : ‖c‖ = 2) :
    proxGradientStep (fun y ↦ ‖y - c‖ ^ 2 / 2)
      (constraintIndicator (closedBall (0 : E) 1)) 1 x = (1 / 2 : ℝ) • c := by
  rw [proxGradientStep_norm_sub_sq_div_two_constraintIndicator
    ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall.isComplete
    (convex_closedBall _ _), metricProj_closedBall 0 zero_le_one,
    centeredRadialRetraction_zero]
  have h := max_norm_one_smul_radialRetraction_one c
  rw [hc, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)] at h
  calc
    radialRetraction 1 c = (1 / 2 : ℝ) • ((2 : ℝ) • radialRetraction 1 c) := by
      rw [smul_smul]; norm_num
    _ = _ := by rw [h]

end TauCeti
