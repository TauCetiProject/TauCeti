/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Affine rescalings of discs

For `R > 0`, the affine map `w ↦ c + R * w` sends the unit disc `ball 0 1` into `ball c R`.
Pulling back a holomorphic injective map `f` on `ball c R` along this map gives a holomorphic
injective map `w ↦ f (c + R * w)` on the unit disc. This is the elementary disc rescaling used to
reduce statements on arbitrary discs to the unit disc.
-/

public section

namespace TauCeti

open Metric Set

/-- The affine rescaling `w ↦ c + R * w` maps the unit disc into `ball c R` when `R > 0`. -/
theorem mapsTo_ball_add_mul {c : ℂ} {R : ℝ} (hR : 0 < R) :
    MapsTo (fun w : ℂ => c + (R : ℂ) * w) (Metric.ball (0 : ℂ) 1) (Metric.ball c R) := by
  intro w hw
  have hw' : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR]
  nlinarith

/-- The affine pullback `w ↦ f (c + R * w)` of a holomorphic injective map on `ball c R` is
holomorphic and injective on the unit disc, for `R > 0`. -/
theorem differentiableOn_and_injOn_comp_affine {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hinj : Set.InjOn f (Metric.ball c R)) :
    DifferentiableOn ℂ (fun w : ℂ => f (c + R * w)) (Metric.ball 0 1) ∧
      Set.InjOn (fun w : ℂ => f (c + R * w)) (Metric.ball 0 1) := by
  have hmaps : MapsTo (fun w : ℂ => c + R * w) (Metric.ball 0 1) (Metric.ball c R) :=
    mapsTo_ball_add_mul hR
  have haff : DifferentiableOn ℂ (fun w : ℂ => c + R * w) (Metric.ball 0 1) := by
    intro w _
    exact ((differentiableAt_const c).add
      ((differentiableAt_const (R : ℂ)).mul differentiableAt_id)).differentiableWithinAt
  refine ⟨hf.comp haff hmaps, fun w1 hw1 w2 hw2 hEq => ?_⟩
  have h1 : c + R * w1 = c + R * w2 := hinj (hmaps hw1) (hmaps hw2) hEq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel h1)

end TauCeti

end
