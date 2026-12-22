/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.Radial.Rescale
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Reflection of the radial coordinate

Radial reflection sends a point of radius `r` on a ray to the point of radius `2L - r`
on the same ray when `0 < r < 2L`. The derivative controls metric gluing across reflected
annular collars.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open scoped ContDiff InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Multiply `x` by the signed scalar `(2L - ‖x‖) / ‖x‖`. On `0 < ‖x‖ < 2 * L`,
the scalar is positive, so the reflection stays on the same ray. -/
def radialReflect (L : ℝ) : V → V :=
  radialRescale (fun r : ℝ ↦ (2 * L - r) / r)

/-- The signed scalar formula for radial reflection; it preserves the ray when
`0 < ‖x‖ < 2 * L`. -/
theorem radialReflect_apply (L : ℝ) (x : V) :
    radialReflect L x = ((2 * L - ‖x‖) / ‖x‖) • x :=
  radialRescale_apply _ x

/-- The reflected point has radius `2L - ‖x‖` on the positive radial interval. -/
theorem norm_radialReflect (L : ℝ) {x : V} (hx : 0 < ‖x‖)
    (h : ‖x‖ ≤ 2 * L) : ‖radialReflect L x‖ = 2 * L - ‖x‖ := by
  rw [radialReflect, norm_radialRescale]
  exact (congrArg (· * ‖x‖) (abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) hx.le))).trans
    (div_mul_cancel₀ _ hx.ne')

/-- Radial reflection is involutive between the radii zero and `2L`. -/
@[simp]
theorem radialReflect_radialReflect (L : ℝ) {x : V} (hx : 0 < ‖x‖)
    (h : ‖x‖ < 2 * L) : radialReflect L (radialReflect L x) = x := by
  have hr : 0 < 2 * L - ‖x‖ := sub_pos.mpr h
  conv_lhs =>
    rw [radialReflect_apply, norm_radialReflect L hx h.le, radialReflect_apply, smul_smul]
  have hc : (2 * L - (2 * L - ‖x‖)) / (2 * L - ‖x‖) *
      ((2 * L - ‖x‖) / ‖x‖) = 1 := by
    field_simp [hr.ne', hx.ne']
    ring
  rw [hc, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial reflection is smooth away from the origin. -/
theorem contDiffAt_radialReflect (L : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (radialReflect L) x :=
  contDiffAt_radialRescale hx
    ((contDiffAt_const.sub contDiffAt_id).div contDiffAt_id (norm_ne_zero_iff.mpr hx))

/-- The Fréchet derivative of radial reflection away from the origin. -/
theorem hasFDerivAt_radialReflect (L : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialReflect L)
      (((2 * L - ‖x‖) / ‖x‖) • ContinuousLinearMap.id ℝ E -
        ((2 * L / ‖x‖ ^ 3) • innerSL ℝ x).smulRight x) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have hb : HasDerivAt (fun r : ℝ ↦ (2 * L - r) / r) (-(2 * L) / ‖x‖ ^ 2) ‖x‖ := by
    convert HasDerivAt.fun_div ((hasDerivAt_const ‖x‖ (2 * L)).sub (hasDerivAt_id' ‖x‖))
      (hasDerivAt_id' ‖x‖) hn using 1
    simp only [Pi.sub_apply]
    ring
  have hc : (-(2 * L) / ‖x‖ ^ 2) / ‖x‖ = -(2 * L / ‖x‖ ^ 3) := by
    rw [div_div, neg_div, ← pow_succ]
  rw [radialReflect]
  convert hasFDerivAt_radialRescale hx hb using 1
  rw [hc]
  ext v
  simp only [sub_eq_add_neg, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, neg_smul]

/-- The derivative of radial reflection applied to a vector. -/
theorem fderiv_radialReflect_apply (L : ℝ) {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (radialReflect L) x v =
      ((2 * L - ‖x‖) / ‖x‖) • v - (2 * L * ⟪x, v⟫_ℝ / ‖x‖ ^ 3) • x := by
  rw [(hasFDerivAt_radialReflect L hx).fderiv]
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, coe_innerSL_apply, smul_eq_mul, div_mul_eq_mul_div₀]

end TauCeti
