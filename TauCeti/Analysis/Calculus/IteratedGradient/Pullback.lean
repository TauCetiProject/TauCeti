/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Pullback of iterated gradients

Pullback along a continuous linear map applies the map to every derivative direction,
including the gradient direction represented using the inner product.
-/

public section

noncomputable section

open TauCeti

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Pullback of iterated gradients along a continuous linear map. -/
def iteratedGradientPullbackL (B : E →L[ℝ] F) :
    (j : ℕ) → IteratedGradient F j →L[ℝ] IteratedGradient E j
  | 0 => B.adjoint
  | j + 1 =>
      (compL ℝ E (IteratedGradient F j) (IteratedGradient E j) (iteratedGradientPullbackL B j)).comp
      ((compL ℝ E F (IteratedGradient F j)).flip B)

/-- Pullback at gradient order is the adjoint map. -/
@[simp]
theorem iteratedGradientPullbackL_zero (B : E →L[ℝ] F) :
    iteratedGradientPullbackL B 0 = B.adjoint := (rfl)

/-- Pullback at successor order precomposes the outer direction and pulls back the result.
Use this with `rw`: simp does not match the dependently indexed left-hand side. -/
theorem iteratedGradientPullbackL_succ_apply (B : E →L[ℝ] F) (j : ℕ)
    (G : IteratedGradient F (j + 1)) :
    iteratedGradientPullbackL B (j + 1) G = (iteratedGradientPullbackL B j).comp (G.comp B) := by
  simp only [iteratedGradientPullbackL, ContinuousLinearMap.comp_apply, flip_apply, compL_apply]
  rw [compL_apply ℝ E F (IteratedGradient F j) G B]

/-- The pullback of an order-`(j + 1)` derivative increases its norm by at most
the `(j + 1)`st power of the operator norm of the linear map. -/
theorem norm_iteratedGradientPullbackL_apply_le (B : E →L[ℝ] F) (j : ℕ) (G : IteratedGradient F j) :
    ‖iteratedGradientPullbackL B j G‖ ≤ ‖B‖ ^ (j + 1) * ‖G‖ := by
  induction j with
  | zero =>
    simpa using B.adjoint.le_opNorm G
  | succ j ih =>
    rw [iteratedGradientPullbackL_succ_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.comp_apply]
    calc
      ‖iteratedGradientPullbackL B j (G (B v))‖ ≤ ‖B‖ ^ (j + 1) * ‖G (B v)‖ := ih _
      _ ≤ ‖B‖ ^ (j + 1) * (‖G‖ * (‖B‖ * ‖v‖)) := by
        gcongr
        exact (G.le_opNorm _).trans (by gcongr; exact B.le_opNorm v)
      _ = _ := by rw [pow_succ]; ring

end ContinuousLinearMap
