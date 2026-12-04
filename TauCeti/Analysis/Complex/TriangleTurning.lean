/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.Contour.Winding.RealIntegral.Argument
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Turning of complex directions along a triangle

In a chart frame aligned with the first edge, that edge has positive real directions. The second
edge and the reversed third edge have directions in the upper half-plane. This puts their angular
increments in a common branch of the argument. At the vertex where those edges meet, their
directions differ by a positive real number. The two angular increments, taken with the boundary
orientation, and the three exterior turns then sum to `2π`.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

namespace Complex

open Set MeasureTheory
open scoped Interval

/-- The angular integrals along the second edge and the reverse of the third edge, with signs
chosen for a counterclockwise boundary, and the three exterior turns sum to `2π`. The directions
of the first edge are positive real and contribute zero angular increment. At the common vertex of
the other two edges, the direction of the second is the direction of the reversed third minus
a positive real number. -/
public theorem integral_im_div_sub_add_triangle_turn_eq_two_pi
    {z₁ z₂ : ℝ → ℂ} {r : ℝ}
    (h₁ : ContDiffOn ℝ 1 z₁ (Icc 0 1)) (h₂ : ContDiffOn ℝ 1 z₂ (Icc 0 1))
    (hi₁ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (z₁ t).im) (hi₂ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (z₂ t).im)
    (hr : 0 < r) (hend : z₁ 1 = z₂ 1 - (r : ℂ)) :
    (∫ t in (0 : ℝ)..1, (deriv z₁ t / z₁ t).im) -
        (∫ t in (0 : ℝ)..1, (deriv z₂ t / z₂ t).im) +
        (z₁ 0).arg + (-(z₂ 1 / z₁ 1)).arg + (-(z₂ 0)⁻¹).arg = 2 * Real.pi := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h₁ h₂ hi₁ hi₂
  rw [integral_im_div_eq_arg_sub_arg_of_im_pos h₁ hi₁,
    integral_im_div_eq_arg_sub_arg_of_im_pos h₂ hi₂, hend,
    arg_neg_div_sub_ofReal (hi₂ 1 right_mem_uIcc) hr,
    arg_neg_inv_of_im_pos (hi₂ 0 left_mem_uIcc)]
  ring

open InnerProductGeometry

/-- The triangle turning formula with each exterior turn expressed as the supplement of its
interior angle. The two positive real numbers `rA` and `rB` give the first edge's tangent
direction at its initial and terminal vertex, respectively. -/
public theorem integral_im_div_sub_add_triangle_exteriorAngle_eq_two_pi
    {z₁ z₂ : ℝ → ℂ} {rA rB r : ℝ}
    (h₁ : ContDiffOn ℝ 1 z₁ (Icc 0 1)) (h₂ : ContDiffOn ℝ 1 z₂ (Icc 0 1))
    (hi₁ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (z₁ t).im) (hi₂ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (z₂ t).im)
    (hA : 0 < rA) (hB : 0 < rB) (hr : 0 < r) (hend : z₁ 1 = z₂ 1 - (r : ℂ)) :
    (∫ t in (0 : ℝ)..1, (deriv z₁ t / z₁ t).im) -
        (∫ t in (0 : ℝ)..1, (deriv z₂ t / z₂ t).im) +
        (Real.pi - angle (-(rB : ℂ)) (z₁ 0)) +
        (Real.pi - angle (-z₁ 1) (-z₂ 1)) +
        (Real.pi - angle (z₂ 0) (rA : ℂ)) = 2 * Real.pi := by
  have hi₁₀ := hi₁ 0 ⟨le_rfl, zero_le_one⟩
  have hi₂₀ := hi₂ 0 ⟨le_rfl, zero_le_one⟩
  have hi₁₁ := hi₁ 1 ⟨zero_le_one, le_rfl⟩
  have hi₂₁ := hi₂ 1 ⟨zero_le_one, le_rfl⟩
  have cornerB : Real.pi - angle (-(rB : ℂ)) (z₁ 0) = (z₁ 0).arg := by
    rw [← angle_neg_left, neg_neg, angle_comm, angle_ofReal_of_im_pos hi₁₀ hB]
  have cornerC : Real.pi - angle (-z₁ 1) (-z₂ 1) = (-(z₂ 1 / z₁ 1)).arg := by
    have him : (z₂ 1 / z₁ 1).im < 0 := by
      rw [hend]
      exact im_div_sub_ofReal_neg hi₂₁ hr
    rw [angle_neg_neg, angle_comm]
    have hangle := angle_eq_abs_arg (ne_zero_of_im_pos hi₂₁) (ne_zero_of_im_pos hi₁₁)
    rw [hangle, abs_of_neg (arg_neg_iff.mpr him)]
    linarith [arg_neg_eq_arg_add_pi_of_im_neg him]
  have cornerA : Real.pi - angle (z₂ 0) (rA : ℂ) = (-(z₂ 0)⁻¹).arg := by
    rw [angle_ofReal_of_im_pos hi₂₀ hA, arg_neg_inv_of_im_pos hi₂₀]
  rw [cornerB, cornerC, cornerA]
  exact integral_im_div_sub_add_triangle_turn_eq_two_pi h₁ h₂ hi₁ hi₂ hr hend

end Complex
