/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.MeasureTheory.Integral.Circle.Average

/-!
# Circular averages of the reciprocal kernel

The angular average of `(w - z)⁻¹` on a centered circle is `w⁻¹` when the pole is outside and
zero when it is inside. The radius equal to the distance to the pole is deliberately excluded:
its angular slice is generally not integrable.

For a circle about an arbitrary centre `c`, the circle average of `z ↦ (z - w)⁻¹` is therefore
`(c - w)⁻¹` when `w` lies outside the closed disc
(`Complex.circleAverage_sub_inv_of_notMem_closedBall`) and `0` when `w` lies inside the open disc
(`Complex.circleAverage_sub_inv_of_mem_ball`). These averages compute the field of a uniformly
charged ring, for instance the velocity induced by a ring of vorticity in the plane.
-/

public section

open Complex MeasureTheory Metric Set
open scoped Real

namespace TauCeti

/-- The contour integral of `z⁻¹ * (w - z)⁻¹` over a centered circle is `I` times the flat
angular average of `(w - z)⁻¹`. -/
theorem circleIntegral_inv_mul_sub_inv_eq {w : ℂ} {r : ℝ} (hr : r ≠ 0) :
    (∮ z in C(0, r), z⁻¹ * (w - z)⁻¹) = I * ∫ θ in 0..2 * π, (w - circleMap 0 r θ)⁻¹ := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [deriv_circleMap, smul_eq_mul]
  have hθ : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr
  field_simp

/-- Partial fractions for the contour integral of `z⁻¹ * (w - z)⁻¹` over a centered circle, for a
pole `w` off the circle. Both sides vanish at `w = 0`. -/
theorem circleIntegral_inv_mul_sub_inv_eq_inv_mul_sub_circleIntegral {w : ℂ} {r : ℝ}
    (hr : r ≠ 0) (hne : ‖w‖ ≠ |r|) :
    (∮ z in C(0, r), z⁻¹ * (w - z)⁻¹) =
      w⁻¹ * ((2 * π * I : ℂ) - ∮ z in C(0, r), (z - w)⁻¹) := by
  have hcongr {f g : ℂ → ℂ} (h : EqOn f g (sphere 0 |r|)) :
      (∮ z in C(0, r), f z) = ∮ z in C(0, r), g z :=
    intervalIntegral.integral_congr fun θ _ => by simp only [h (circleMap_mem_sphere' 0 r θ)]
  by_cases hw : w = 0
  · subst w
    rw [inv_zero, zero_mul]
    calc
      _ = ∮ z in C(0, r), (-1 : ℂ) * (z - 0) ^ (-2 : ℤ) := by
        refine hcongr fun z _ => ?_
        simp [zpow_neg, pow_two]
      _ = -(∮ z in C(0, r), (z - 0) ^ (-2 : ℤ)) := by
        rw [circleIntegral.integral_const_mul]
        ring
      _ = 0 := by rw [circleIntegral.integral_sub_zpow_of_ne (by decide)]; simp
  have hz : ∀ z ∈ sphere (0 : ℂ) |r|, z ≠ 0 := by
    intro z hz hz0
    exact hr (abs_eq_zero.mp (by simpa [hz0] using (mem_sphere_iff_norm.mp hz).symm))
  have hzw : ∀ z ∈ sphere (0 : ℂ) |r|, z - w ≠ 0 := by
    intro z hz heq
    exact hne (by simpa [sub_eq_zero.mp heq] using mem_sphere_iff_norm.mp hz)
  have h0 : CircleIntegrable (fun z : ℂ => z⁻¹) 0 r := by
    simpa only [sub_zero] using (circleIntegrable_sub_inv_iff (c := 0) (w := 0) (R := r)).mpr
      (Or.inr (by simpa [eq_comm] using hr))
  have h1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹) 0 r :=
    circleIntegrable_sub_inv_iff.mpr (Or.inr (by simpa using hne))
  calc
    _ = ∮ z in C(0, r), w⁻¹ * (z⁻¹ - (z - w)⁻¹) := by
      refine hcongr fun z hz' => ?_
      have hz0 := hz z hz'
      have hzw0 := hzw z hz'
      have hwz0 : w - z ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hzw0).symm
      field_simp [hw, hz0, hzw0, hwz0]
      ring
    _ = _ := by
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub h0 h1]
      simpa only [sub_zero] using congrArg (fun v => w⁻¹ * (v - ∮ z in C(0,r), (z - w)⁻¹))
        (circleIntegral.integral_sub_center_inv 0 hr)

/-- The flat angular average of the Cauchy kernel on a circle, away from the exceptional
radius meeting its pole. The value at a zero pole is included. -/
theorem integral_circleMap_sub_inv {w : ℂ} {r : ℝ} (hr : 0 < r) (hne : ‖w‖ ≠ r) :
    (∫ θ in 0..2 * π, (w - circleMap 0 r θ)⁻¹) =
      if r < ‖w‖ then (2 * π : ℂ) / w else 0 := by
  have hangle := circleIntegral_inv_mul_sub_inv_eq (w := w) hr.ne'
  have hsplit := circleIntegral_inv_mul_sub_inv_eq_inv_mul_sub_circleIntegral hr.ne'
    (by rwa [abs_of_pos hr])
  rw [hangle] at hsplit
  by_cases hwr : r < ‖w‖
  · rw [TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist hr.le
      (by simpa only [dist_zero_right] using hwr), sub_zero] at hsplit
    rw [ite_eq_left hwr]
    apply mul_left_cancel₀ I_ne_zero
    rw [hsplit]
    field_simp
  · have hwball : w ∈ ball (0 : ℂ) r := by
      simpa using lt_of_le_of_ne (not_lt.mp hwr) hne
    rw [circleIntegral.integral_sub_inv_of_mem_ball hwball, sub_self, mul_zero] at hsplit
    simpa [hwr] using (mul_eq_zero.mp hsplit).resolve_left I_ne_zero

/-- The same angular mean on the symmetric polar interval. -/
theorem integral_neg_pi_pi_circleMap_sub_inv {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hne : ‖w‖ ≠ r) :
    (∫ θ in -π..π, (w - circleMap 0 r θ)⁻¹) =
      if r < ‖w‖ then (2 * π : ℂ) / w else 0 := by
  have hp := ((periodic_circleMap 0 r).comp (fun z : ℂ => (w - z)⁻¹)).intervalIntegral_add_eq
    (-π) 0
  have heq : -π + 2 * π = π := by ring
  rw [heq, zero_add] at hp
  exact hp.trans (integral_circleMap_sub_inv hr hne)

end TauCeti

namespace Complex

/-- Translating the pole to `w - c`: the circle average of the Cauchy kernel `z ↦ (z - w)⁻¹` over
a circle about `c` is minus the angular mean of `θ ↦ ((w - c) - circleMap 0 |R| θ)⁻¹` on the
centred circle of radius `|R|`. -/
private theorem circleAverage_sub_inv_eq_neg_integral (c w : ℂ) (R : ℝ) :
    Real.circleAverage (fun z ↦ (z - w)⁻¹) c R =
      -((2 * π)⁻¹ • ∫ θ in -π..π, ((w - c) - circleMap 0 |R| θ)⁻¹) := by
  have hsub (θ : ℝ) : (circleMap c |R| θ - w)⁻¹ = -((w - c) - circleMap 0 |R| θ)⁻¹ := by
    rw [← circleMap_sub_center, ← inv_neg, neg_sub]
    ring_nf
  rw [← Real.circleAverage_abs_radius, TauCeti.circleAverage_eq_integral_neg_pi_pi]
  simp_rw [hsub, intervalIntegral.integral_neg, smul_neg]

/-- The circle average of the Cauchy kernel `z ↦ (z - w)⁻¹` over a circle about `c` that does not
enclose `w` is its value `(c - w)⁻¹` at the centre. -/
theorem circleAverage_sub_inv_of_notMem_closedBall {c w : ℂ} {R : ℝ}
    (hw : w ∉ closedBall c |R|) :
    Real.circleAverage (fun z ↦ (z - w)⁻¹) c R = (c - w)⁻¹ := by
  rcases (abs_nonneg R).eq_or_lt with hR | hR
  · rw [← Real.circleAverage_abs_radius, ← hR, Real.circleAverage_zero]
  have hwc : |R| < ‖w - c‖ := by simpa [dist_eq_norm] using hw
  rw [circleAverage_sub_inv_eq_neg_integral,
    TauCeti.integral_neg_pi_pi_circleMap_sub_inv hR hwc.ne', ite_eq_left hwc, real_smul]
  push_cast
  rw [← neg_sub w c, inv_neg]
  field_simp

/-- The circle average of the Cauchy kernel `z ↦ (z - w)⁻¹` over a circle about `c` that encloses
`w` vanishes. -/
theorem circleAverage_sub_inv_of_mem_ball {c w : ℂ} {R : ℝ} (hw : w ∈ ball c |R|) :
    Real.circleAverage (fun z ↦ (z - w)⁻¹) c R = 0 := by
  have hwc : ‖w - c‖ < |R| := by simpa [dist_eq_norm] using hw
  have hR : 0 < |R| := (norm_nonneg _).trans_lt hwc
  rw [circleAverage_sub_inv_eq_neg_integral,
    TauCeti.integral_neg_pi_pi_circleMap_sub_inv hR hwc.ne, ite_eq_right hwc.not_gt, smul_zero,
    neg_zero]

end Complex
