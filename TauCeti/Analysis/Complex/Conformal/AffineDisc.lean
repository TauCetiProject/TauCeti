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
map `w ↦ f (c + R * w)` on the unit disc (`DifferentiableOn.comp_affine_ball`) and an injective
map (`Set.InjOn.comp_affine_ball`). This is the elementary disc rescaling used to reduce statements
on arbitrary discs to the unit disc.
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

/-- The affine pullback `w ↦ f (c + R * w)` of a holomorphic map on `ball c R` into a complex
normed space is holomorphic on the unit disc, for `R > 0`. -/
theorem _root_.DifferentiableOn.comp_affine_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hR : 0 < R) :
    DifferentiableOn ℂ (fun w : ℂ => f (c + R * w)) (Metric.ball 0 1) := by
  have hmaps : MapsTo (fun w : ℂ => c + (R : ℂ) * w) (Metric.ball 0 1) (Metric.ball c R) :=
    mapsTo_ball_add_mul hR
  have haff : ∀ w : ℂ, DifferentiableAt ℂ (fun w : ℂ => c + (R : ℂ) * w) w := fun w =>
    (differentiableAt_const c).add ((differentiableAt_const (R : ℂ)).mul differentiableAt_id)
  intro w hw
  have hmem : c + (R : ℂ) * w ∈ Metric.ball c R := hmaps hw
  have hfd : DifferentiableAt ℂ f (c + (R : ℂ) * w) :=
    (hf _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
  exact (hfd.comp w (haff w)).differentiableWithinAt

/-- The affine pullback `w ↦ f (c + R * w)` of an injective map on `ball c R` is injective on the
unit disc, for `R > 0`. -/
theorem _root_.Set.InjOn.comp_affine_ball {α : Type*} {f : ℂ → α} {c : ℂ} {R : ℝ}
    (hinj : Set.InjOn f (Metric.ball c R)) (hR : 0 < R) :
    Set.InjOn (fun w : ℂ => f (c + R * w)) (Metric.ball 0 1) := by
  have hmaps : MapsTo (fun w : ℂ => c + (R : ℂ) * w) (Metric.ball 0 1) (Metric.ball c R) :=
    mapsTo_ball_add_mul hR
  intro w1 hw1 w2 hw2 hEq
  have h1 : c + (R : ℂ) * w1 = c + (R : ℂ) * w2 := hinj (hmaps hw1) (hmaps hw2) hEq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel h1)

end TauCeti

end
