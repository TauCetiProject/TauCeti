/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Path
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Rotations of the plane and derivatives along the unit circle

The rotation `t ↦ e^{it} z` of a point `z` of the plane preserves its norm and has velocity
`i e^{it} z`. A function `φ` on the plane has a *derivative along the rotations* at a point `w` of
the unit circle when `t ↦ φ (e^{it} w)` is differentiable at `t = 0`; this is the derivative of the
boundary values of `φ` in the angle. Such a derivative at every point of the circle gives the
derivative of `t ↦ φ (e^{it} w)` at every `t`, and a bound `M` on it makes `φ` `2 M`-Lipschitz on
the circle, since the arc between two points is at most `π / 2` times their distance
(`Complex.abs_arg_le_pi_div_two_mul_norm_sub_one`).

## Main declarations

* `TauCeti.norm_exp_I_mul_mul`: rotations preserve the norm, so they preserve the spheres, open
  balls and closed balls about `0` (`TauCeti.exp_I_mul_mul_mem_sphere_iff`,
  `TauCeti.exp_I_mul_mul_mem_ball_iff`, `TauCeti.exp_I_mul_mul_mem_closedBall_iff`).
* `TauCeti.ballRotationLoop`: the loop `s ↦ p + (z - p) e^{2πiks}` in an open disc about `p`, which
  winds `k` times around the centre.
* `TauCeti.hasDerivAt_exp_I_mul_mul`: the rotation `t ↦ e^{it} z` has velocity `i e^{it} z`.
* `TauCeti.hasDerivAt_comp_exp_I_mul_mul`: a derivative along the rotations at every point of the
  circle gives the derivative of `t ↦ φ (e^{it} w)` at every `t`.
* `TauCeti.hasDerivAt_comp_circleMap`, `TauCeti.continuous_comp_circleMap_of_hasDerivAt`: the same
  derivative read in the angle, `θ ↦ φ (e^{iθ})`, and the continuity it implies.
* `TauCeti.lipschitzOnWith_sphere_of_hasDerivAt_exp_I_mul_mul`: a derivative along the rotations
  bounded by `M` makes a function `2 M`-Lipschitz on the circle.
-/

public section

namespace TauCeti

open Complex Metric Set
open scoped NNReal Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rotations preserve the norm: `‖e^{it} z‖ = ‖z‖`. -/
theorem norm_exp_I_mul_mul (t : ℝ) (z : ℂ) : ‖exp (I * t) * z‖ = ‖z‖ := by
  rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]

/-- Rotations preserve the sphere `sphere 0 r`. -/
theorem exp_I_mul_mul_mem_sphere_iff {t : ℝ} {z : ℂ} {r : ℝ} :
    exp (I * t) * z ∈ sphere (0 : ℂ) r ↔ z ∈ sphere 0 r := by
  rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_exp_I_mul_mul]

/-- Rotations preserve the open ball `ball 0 r`. -/
theorem exp_I_mul_mul_mem_ball_iff {t : ℝ} {z : ℂ} {r : ℝ} :
    exp (I * t) * z ∈ ball (0 : ℂ) r ↔ z ∈ ball 0 r := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_exp_I_mul_mul]

/-- Rotations preserve the closed ball `closedBall 0 r`. -/
theorem exp_I_mul_mul_mem_closedBall_iff {t : ℝ} {z : ℂ} {r : ℝ} :
    exp (I * t) * z ∈ closedBall (0 : ℂ) r ↔ z ∈ closedBall 0 r := by
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_exp_I_mul_mul]

/-- **The rotation loops of a disc.** For a point `z` of the open disc of radius `R` about `p` and
an integer `k`, the loop `s ↦ p + (z - p) e^{2πiks}` at `z`. When `z ≠ p` it stays in the punctured
disc (`TauCeti.ballRotationLoop_ne_center`) and winds `k` times around the centre. -/
noncomputable def ballRotationLoop {p : ℂ} {R : ℝ} (z : ball p R) (k : ℤ) : Path z z where
  toFun s := ⟨p + (z - p) * exp ((2 * π * k * s : ℝ) * I), by
    rw [mem_ball_iff_norm, add_sub_cancel_left, mul_comm, mul_comm _ I, norm_exp_I_mul_mul]
    exact mem_ball_iff_norm.1 z.property⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext <| by
    have h : ((2 * π * k * (1 : unitInterval) : ℝ) : ℂ) * I = k * (2 * π * I) := by
      push_cast
      ring
    exact (congrArg (fun a ↦ p + ((z : ℂ) - p) * exp a) h).trans
      (by rw [exp_int_mul_two_pi_mul_I, mul_one, add_sub_cancel])

/-- The value of the rotation loop at `s`. -/
@[simp]
theorem coe_ballRotationLoop_apply {p : ℂ} {R : ℝ} (z : ball p R) (k : ℤ) (s : unitInterval) :
    (ballRotationLoop z k s : ℂ) = p + (z - p) * exp ((2 * π * k * s : ℝ) * I) :=
  (rfl)

/-- The rotation loop at a point other than the centre avoids the centre. -/
theorem ballRotationLoop_ne_center {p : ℂ} {R : ℝ} {z : ball p R} (hz : (z : ℂ) ≠ p) (k : ℤ)
    (s : unitInterval) : (ballRotationLoop z k s : ℂ) ≠ p := by
  rw [coe_ballRotationLoop_apply, Ne, add_eq_left]
  exact mul_ne_zero (sub_ne_zero.2 hz) (exp_ne_zero _)

/-- The rotation `t ↦ e^{it} z` has velocity `i e^{it} z`. -/
theorem hasDerivAt_exp_I_mul_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (I * t) * z) (I * (exp (I * t) * z)) t := by
  convert (((ofRealCLM.hasDerivAt (x := t)).const_mul I).cexp).mul_const z using 1
  · simp only [ofRealCLM_apply]
  · simp only [ofRealCLM_apply, ofReal_one, mul_one]
    ring

/-- A derivative along the rotations at every point of the unit circle gives the derivative of
`t ↦ φ (e^{it} w)` at every `t`, not only at `t = 0`. -/
theorem hasDerivAt_comp_exp_I_mul_mul {φ v : ℂ → E}
    (hv : ∀ w ∈ sphere (0 : ℂ) 1, HasDerivAt (fun t : ℝ ↦ φ (exp (I * t) * w)) (v w) 0)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ φ (exp (I * t) * w)) (v (exp (I * t) * w)) t := by
  have h := HasDerivAt.comp_sub_const t t (by
    rw [sub_self]
    exact hv (exp (I * t) * w) (exp_I_mul_mul_mem_sphere_iff.2 hw))
  convert h using 2 with x
  rw [← mul_assoc, ← exp_add]
  push_cast
  rw [show I * (x - t) + I * t = I * x by ring]

/-- A derivative of the boundary values along the rotations, read in the angle: `θ ↦ φ (e^{iθ})`
has derivative `v (e^{iθ})` at every `θ`. -/
theorem hasDerivAt_comp_circleMap {φ v : ℂ → E}
    (hv : ∀ w ∈ sphere (0 : ℂ) 1, HasDerivAt (fun t : ℝ ↦ φ (exp (I * t) * w)) (v w) 0)
    (θ : ℝ) : HasDerivAt (fun θ ↦ φ (circleMap 0 1 θ)) (v (circleMap 0 1 θ)) θ := by
  have hc (θ : ℝ) : circleMap 0 1 θ = exp (I * θ) * 1 := by
    simp only [circleMap, zero_add, ofReal_one, one_mul, mul_one, mul_comm I]
  simpa only [← hc] using hasDerivAt_comp_exp_I_mul_mul hv (w := 1) (by simp) θ

/-- A derivative along the rotations at every point of the unit circle makes the boundary values
`θ ↦ φ (e^{iθ})` continuous. -/
theorem continuous_comp_circleMap_of_hasDerivAt {φ v : ℂ → E}
    (hv : ∀ w ∈ sphere (0 : ℂ) 1, HasDerivAt (fun t : ℝ ↦ φ (exp (I * t) * w)) (v w) 0) :
    Continuous fun θ ↦ φ (circleMap 0 1 θ) :=
  continuous_iff_continuousAt.2 fun θ ↦ (hasDerivAt_comp_circleMap hv θ).continuousAt

/-- **A derivative along the rotations bounds the oscillation on the circle.** If at every point
`w` of the unit circle `t ↦ φ (e^{it} w)` has derivative `v w` at `t = 0`, and `‖v‖ ≤ M` on the
circle, then `φ` is `2 M`-Lipschitz on the circle: the arc between two points is at most twice
their distance. -/
theorem lipschitzOnWith_sphere_of_hasDerivAt_exp_I_mul_mul {φ v : ℂ → E} {M : ℝ≥0}
    (hv : ∀ w ∈ sphere (0 : ℂ) 1, HasDerivAt (fun t : ℝ ↦ φ (exp (I * t) * w)) (v w) 0)
    (hM : ∀ w ∈ sphere (0 : ℂ) 1, ‖v w‖ ≤ M) : LipschitzOnWith (2 * M) φ (sphere 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' ↦ ?_
  have hw1 := mem_sphere_zero_iff_norm.1 hw
  have hw1' := mem_sphere_zero_iff_norm.1 hw'
  -- Write `w = e^{is} w'` with `|s| ≤ π`.
  have hw0' : w' ≠ 0 := norm_ne_zero_iff.1 (by rw [hw1']; exact one_ne_zero)
  set s := arg (w / w')
  have hws : exp (I * s) * w' = w := by
    have h := norm_mul_exp_arg_mul_I (w / w')
    rw [norm_div, hw1, hw1', div_one, ofReal_one, one_mul] at h
    rw [mul_comm I, h, div_mul_cancel₀ _ hw0']
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ φ (exp (I * t) * w'))
    (fun t _ ↦ (hasDerivAt_comp_exp_I_mul_mul hv hw' t).hasDerivWithinAt)
    (fun t _ ↦ hM _ (exp_I_mul_mul_mem_sphere_iff.2 hw'))
    (mem_univ 0) (mem_univ s)
  simp only [ofReal_zero, mul_zero, exp_zero, one_mul, hws, sub_zero, Real.norm_eq_abs] at hmv
  have hchord : |s| ≤ 2 * dist w w' := by
    have h := abs_arg_le_pi_div_two_mul_norm_sub_one (z := w / w')
      (by rw [norm_div, hw1, hw1', div_one])
    rw [div_sub_one hw0', norm_div, hw1',
      div_one, ← dist_eq_norm] at h
    exact h.trans (by gcongr; linarith [Real.pi_le_four])
  rw [dist_eq_norm]
  calc ‖φ w - φ w'‖ ≤ M * |s| := hmv
    _ ≤ M * (2 * dist w w') := by gcongr
    _ = ((2 * M : ℝ≥0) : ℝ) * dist w w' := by push_cast; ring

end TauCeti
