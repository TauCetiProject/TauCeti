/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Growth of functions with a bounded second derivative

Let `f` be a `C²` map on a real normed space whose second derivative is bounded by `C`. By the
mean value inequality its derivative grows at most linearly,
`‖f' x‖ ≤ ‖f' 0‖ + C ‖x‖`, and the function itself at most quadratically,
`‖f x‖ ≤ ‖f 0‖ + ‖f' 0‖ ‖x‖ + C ‖x‖²`. Such bounds give the integrability of `f`, `f'` and their
compositions with linear maps against measures with finite second moments, for instance Gaussian
measures.

## Main results

* `ContDiff.norm_fderiv_le_of_norm_iteratedFDeriv_two_le`: linear growth of the derivative.
* `ContDiff.norm_le_of_norm_iteratedFDeriv_two_le`: quadratic growth of the function.
-/

public section

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {C : ℝ}

/-- A bounded second derivative makes the first derivative grow at most linearly. -/
theorem _root_.ContDiff.norm_fderiv_le_of_norm_iteratedFDeriv_two_le (hf : ContDiff ℝ 2 f)
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x : E) :
    ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f 0‖ + C * ‖x‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hf.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt)
    (fun y _ ↦ (norm_fderiv_fderiv f y).trans_le (hf₂ y)) (Set.mem_univ 0) (Set.mem_univ x)
  calc ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f 0‖ + ‖fderiv ℝ f x - fderiv ℝ f 0‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := by simpa using h

/-- A bounded second derivative makes the function grow at most quadratically. -/
theorem _root_.ContDiff.norm_le_of_norm_iteratedFDeriv_two_le (hf : ContDiff ℝ 2 f)
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x : E) :
    ‖f x‖ ≤ ‖f 0‖ + ‖fderiv ℝ f 0‖ * ‖x‖ + C * ‖x‖ ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf₂ 0)
  have h := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hf.differentiable (by norm_num)) y) (C := ‖fderiv ℝ f 0‖ + C * ‖x‖)
    (fun y hy ↦ (hf.norm_fderiv_le_of_norm_iteratedFDeriv_two_le hf₂ y).trans
      (by gcongr; simpa using hy))
    (x := 0) (y := x) (Metric.mem_closedBall_self (norm_nonneg x)) (by simp)
  simp only [sub_zero] at h
  calc ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := by nlinarith [h]

end TauCeti
