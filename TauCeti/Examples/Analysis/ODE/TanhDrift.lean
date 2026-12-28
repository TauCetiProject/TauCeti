/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.ODE.TravelTime

/-!
# The equation `z' = 1 - tanh (C - z) / 2`

The velocity `1 - tanh (C - z) / 2` lies between `1 / 2` and `3 / 2`, so a solution crosses the
whole line. Its travel time has the closed form

  `F z = -(4 / 3) (C - z) - (2 / 3) log (2 cosh (C - z) - sinh (C - z))`,

a smooth increasing bijection of the line with smooth inverse and with derivative
`1 / (1 - tanh (C - z) / 2)` between `2 / 3` and `2`. The solution that starts at `z₀` is
`t ↦ F⁻¹ (t + F z₀)`. If `z₀ < C`, it reaches `C` for the first time at the positive time
`F C - F z₀`, and it is below `C` before that time.

The velocity is `1 - cos (g z) / 2` for the solution `g z = 2 arctan (exp (z - C))` of `g' = sin g`
(`TauCeti.Examples.TanhDrift.velocity_eq_one_sub_cos`). It is the drift of `Z = g⁻¹ (Y)` with
respect to the bracket of `X` when `Y` solves `dY = sin Y dX + sin Y d[X]` with values in `(0, π)`.

## Main results

* `TauCeti.Examples.TanhDrift.hasDerivAt_travelTime`: the derivative of the travel time.
* `TauCeti.Examples.TanhDrift.isIntegralCurve_iff`: the solutions are the curves
  `t ↦ F⁻¹ (t + F (z 0))`.
* `TauCeti.Examples.TanhDrift.existsUnique_isIntegralCurve`: the initial value problem has exactly
  one solution defined for all times.
* `TauCeti.Examples.TanhDrift.apply_eq_iff`, `TauCeti.Examples.TanhDrift.apply_lt_iff`: the time at
  which a solution is at `x`, and the times at which it is below `x`.
* `TauCeti.Examples.TanhDrift.isLeast_setOf_eq`: the first time at which a solution that starts
  at or below `x` is at `x`, for example for `x = C`.
-/

public section

open Real Set

namespace TauCeti.Examples.TanhDrift

variable {C : ℝ} {z : ℝ → ℝ}

/-- The velocity `1 - tanh (C - x) / 2`. -/
noncomputable def velocity (C x : ℝ) : ℝ := 1 - tanh (C - x) / 2

/-- Unfolding lemma for `velocity`. -/
theorem velocity_def (C x : ℝ) : velocity C x = 1 - tanh (C - x) / 2 := (rfl)

/-- The travel time `-(4 / 3) (C - x) - (2 / 3) log (2 cosh (C - x) - sinh (C - x))`. -/
noncomputable def travelTime (C x : ℝ) : ℝ :=
  -(4 / 3) * (C - x) - 2 / 3 * log (2 * cosh (C - x) - sinh (C - x))

/-- Unfolding lemma for `travelTime`. -/
theorem travelTime_def (C x : ℝ) :
    travelTime C x = -(4 / 3) * (C - x) - 2 / 3 * log (2 * cosh (C - x) - sinh (C - x)) := (rfl)

/-- The velocity at `x` is `1 - cos (g x) / 2` for `g x = 2 arctan (exp (x - C))`. -/
theorem velocity_eq_one_sub_cos (C x : ℝ) :
    velocity C x = 1 - cos (2 * arctan (exp (x - C))) / 2 := by
  have h : exp (C - x) = (exp (x - C))⁻¹ := by rw [← exp_neg, neg_sub]
  rw [velocity_def, cos_two_mul, cos_sq_arctan, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, neg_sub, h]
  field_simp
  ring

/-- The velocity is greater than `1 / 2`. -/
theorem half_lt_velocity (C x : ℝ) : 1 / 2 < velocity C x := by
  rw [velocity_def]
  linarith [tanh_lt_one (C - x)]

/-- The velocity is less than `3 / 2`. -/
theorem velocity_lt (C x : ℝ) : velocity C x < 3 / 2 := by
  rw [velocity_def]
  linarith [neg_one_lt_tanh (C - x)]

/-- The velocity is positive. -/
theorem velocity_pos (C x : ℝ) : 0 < velocity C x := (half_lt_velocity C x).trans' (by norm_num)

/-- The argument `2 cosh x - sinh x` of the logarithm in the travel time is positive. -/
theorem two_mul_cosh_sub_sinh_pos (x : ℝ) : 0 < 2 * cosh x - sinh x := by
  linarith [cosh_pos x, sinh_lt_cosh x]

/-- The travel time has derivative `1 / (1 - tanh (C - x) / 2)`. -/
theorem hasDerivAt_travelTime (C x : ℝ) : HasDerivAt (travelTime C) (velocity C x)⁻¹ x := by
  have hpos := two_mul_cosh_sub_sinh_pos (C - x)
  have hw : HasDerivAt (fun x ↦ C - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub C
  have h := (hw.const_mul (-(4 / 3))).fun_sub
    ((((hw.cosh.const_mul 2).fun_sub hw.sinh).log hpos.ne').const_mul (2 / 3))
  rw [funext (travelTime_def C)]
  refine h.congr_deriv ?_
  have hc := (cosh_pos (C - x)).ne'
  have hv : velocity C x = (2 * cosh (C - x) - sinh (C - x)) / (2 * cosh (C - x)) := by
    rw [velocity_def, tanh_eq_sinh_div_cosh]
    field_simp
  rw [hv, inv_div]
  field_simp
  ring

/-- The derivative of the travel time is greater than `2 / 3`. -/
theorem lt_inv_velocity (C x : ℝ) : 2 / 3 < (velocity C x)⁻¹ := by
  rw [lt_inv_comm₀ (by norm_num) (velocity_pos C x)]
  norm_num [velocity_lt C x]

/-- The derivative of the travel time is less than `2`. -/
theorem inv_velocity_lt (C x : ℝ) : (velocity C x)⁻¹ < 2 := by
  rw [inv_lt_comm₀ (velocity_pos C x) (by norm_num)]
  simpa using half_lt_velocity C x

/-- The travel time is smooth. -/
theorem contDiff_travelTime (C : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (travelTime C) := by
  have hw : ContDiff ℝ n fun x ↦ C - x := contDiff_const.sub contDiff_id
  rw [funext (travelTime_def C)]
  exact (contDiff_const.mul hw).sub (contDiff_const.mul
    (((contDiff_const.mul hw.cosh).sub hw.sinh).log
      fun x ↦ (two_mul_cosh_sub_sinh_pos (C - x)).ne'))

/-- The travel time is strictly increasing. -/
theorem strictMono_travelTime (C : ℝ) : StrictMono (travelTime C) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_travelTime C) fun x ↦ inv_pos.2 (velocity_pos C x)

/-- The travel time takes every real value. -/
theorem surjective_travelTime (C : ℝ) : Function.Surjective (travelTime C) :=
  surjective_of_le_abs_deriv (by norm_num : (0 : ℝ) < 2 / 3) fun x ↦ by
    rw [(hasDerivAt_travelTime C x).deriv]
    exact (lt_inv_velocity C x).le.trans (le_abs_self _)

/-- The travel time as an increasing bijection of the line. -/
noncomputable def travelTimeOrderIso (C : ℝ) : ℝ ≃o ℝ :=
  (strictMono_travelTime C).orderIsoOfSurjective _ (surjective_travelTime C)

/-- The order isomorphism `travelTimeOrderIso C` is the travel time. -/
@[simp]
theorem coe_travelTimeOrderIso (C : ℝ) : ⇑(travelTimeOrderIso C) = travelTime C :=
  StrictMono.coe_orderIsoOfSurjective _ (strictMono_travelTime C) (surjective_travelTime C)

/-- The inverse of `travelTimeOrderIso C` is a left inverse of the travel time. -/
@[simp]
theorem travelTimeOrderIso_symm_travelTime (C x : ℝ) :
    (travelTimeOrderIso C).symm (travelTime C x) = x := by
  rw [← coe_travelTimeOrderIso, OrderIso.symm_apply_apply]

/-- The inverse of `travelTimeOrderIso C` is a right inverse of the travel time. -/
@[simp]
theorem travelTime_travelTimeOrderIso_symm (C y : ℝ) :
    travelTime C ((travelTimeOrderIso C).symm y) = y := by
  rw [← coe_travelTimeOrderIso, OrderIso.apply_symm_apply]

/-- The inverse of the travel time is smooth. -/
theorem contDiff_travelTimeOrderIso_symm (C : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (travelTimeOrderIso C).symm := by
  have hd (x : ℝ) : HasDerivAt (travelTimeOrderIso C).toHomeomorph (velocity C x)⁻¹ x := by
    simpa only [OrderIso.coe_toHomeomorph, coe_travelTimeOrderIso] using hasDerivAt_travelTime C x
  have hc : ContDiff ℝ n (travelTimeOrderIso C).toHomeomorph := by
    simpa only [OrderIso.coe_toHomeomorph, coe_travelTimeOrderIso] using contDiff_travelTime C
  simpa only [OrderIso.coe_toHomeomorph_symm] using
    (travelTimeOrderIso C).toHomeomorph.contDiff_symm_deriv
      (fun x ↦ inv_ne_zero (velocity_pos C x).ne') hd hc

/-- **The explicit solution.** A curve `z` solves `z' = 1 - tanh (C - z) / 2` for all times if and
only if `z t = F⁻¹ (t + F (z 0))` for all `t`, where `F` is the travel time. -/
theorem isIntegralCurve_iff : IsIntegralCurve z (fun _ ↦ velocity C) ↔
    ∀ t, z t = (travelTimeOrderIso C).symm (t + travelTime C (z 0)) := by
  simp [isIntegralCurve_iff_forall_eq_add (hasDerivAt_travelTime C)
    fun x ↦ (velocity_pos C x).ne', OrderIso.eq_symm_apply]

/-- **The initial value problem.** Exactly one solution of `z' = 1 - tanh (C - z) / 2` that is
defined for all times starts at `z₀`. -/
theorem existsUnique_isIntegralCurve (C z₀ : ℝ) :
    ∃! z : ℝ → ℝ, IsIntegralCurve z (fun _ ↦ velocity C) ∧ z 0 = z₀ :=
  existsUnique_isIntegralCurve_of_hasDerivAt_inv (hasDerivAt_travelTime C)
    (fun x ↦ (velocity_pos C x).ne') (surjective_travelTime C) z₀

/-- A solution is at `x` exactly at the time `F x - F (z 0)`, where `F` is the travel time. -/
theorem apply_eq_iff (hz : IsIntegralCurve z fun _ ↦ velocity C) {t x : ℝ} :
    z t = x ↔ t = travelTime C x - travelTime C (z 0) := by
  rw [isIntegralCurve_iff.1 hz t, OrderIso.symm_apply_eq, coe_travelTimeOrderIso, eq_sub_iff_add_eq]

/-- A solution is below `x` exactly before the time `F x - F (z 0)`, where `F` is the travel
time. -/
theorem apply_lt_iff (hz : IsIntegralCurve z fun _ ↦ velocity C) {t x : ℝ} :
    z t < x ↔ t < travelTime C x - travelTime C (z 0) := by
  rw [isIntegralCurve_iff.1 hz t, OrderIso.symm_apply_lt, coe_travelTimeOrderIso, lt_sub_iff_add_lt]

/-- **The first hit of a level.** For a solution that starts at or below `x`, the least time `t ≥ 0`
with `z t = x` is `F x - F (z 0)`, where `F` is the travel time. The case `x = C` is the first hit
of the parameter `C`. -/
theorem isLeast_setOf_eq (hz : IsIntegralCurve z fun _ ↦ velocity C) {x : ℝ} (h : z 0 ≤ x) :
    IsLeast {t | 0 ≤ t ∧ z t = x} (travelTime C x - travelTime C (z 0)) :=
  ⟨⟨sub_nonneg.2 ((strictMono_travelTime C).monotone h), (apply_eq_iff hz).2 rfl⟩,
    fun _ ht ↦ ((apply_eq_iff hz).1 ht.2).ge⟩

/-- The first hit of `x` from a point `z₀` below `x` happens at a positive time. -/
theorem travelTime_sub_pos {z₀ x : ℝ} (h : z₀ < x) : 0 < travelTime C x - travelTime C z₀ :=
  sub_pos.2 (strictMono_travelTime C h)

end TauCeti.Examples.TanhDrift
