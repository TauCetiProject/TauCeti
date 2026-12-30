/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Trigonometric bounds on additive circles

This file records Jordan's sine lower bounds relating the circle norm on `UnitAddCircle = ℝ / ℤ`
to `|sin (π * t)|`:

* `Real.two_mul_norm_unitAddCircle_le_abs_sin`: `2 * ‖(t : UnitAddCircle)‖ ≤ |sin (π * t)|`.
* `Real.four_mul_norm_unitAddCircle_sq_le_sin_sq`:
  `4 * ‖(t : UnitAddCircle)‖ ^ 2 ≤ sin (π * t) ^ 2`.
* `Real.eight_mul_norm_unitAddCircle_sq_le_one_sub_cos`:
  `8 * ‖(t : UnitAddCircle)‖ ^ 2 ≤ 1 - cos (2 * π * t)`.

On the circle of length `2π / k` it compares the cosine of a real number with that of the norm of
its class:

* `Real.cos_le_cos_norm_addCircle`: `cos x ≤ cos ‖(x : AddCircle (2 * π / k))‖`.
-/

public section

namespace Real

/-- Jordan's sine lower bound on `UnitAddCircle = ℝ / ℤ`:
`2 * ‖(t : UnitAddCircle)‖ ≤ |sin (π * t)|`. -/
theorem two_mul_norm_unitAddCircle_le_abs_sin (t : ℝ) :
    2 * ‖(t : UnitAddCircle)‖ ≤ |Real.sin (Real.pi * t)| := by
  set u : ℝ := t - round t
  have hu : ‖(t : UnitAddCircle)‖ = |u| := UnitAddCircle.norm_eq
  have hle : |u| ≤ 1 / 2 := abs_sub_round t
  have hsin_le : 2 * |u| ≤ Real.sin (Real.pi / 2 * (2 * |u|)) :=
    Real.le_sin_mul (by positivity) (by linarith)
  have harg : Real.pi / 2 * (2 * |u|) = Real.pi * |u| := by ring
  have habs_u : |Real.sin (Real.pi * |u|)| = |Real.sin (Real.pi * u)| := by
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, abs_neg]
  have habs_t : |Real.sin (Real.pi * u)| = |Real.sin (Real.pi * t)| := by
    have hsub : Real.pi * u = Real.pi * t - (round t : ℤ) * Real.pi := by
      simp only [u]; ring
    rw [hsub]
    simp [Real.sin_sub_int_mul_pi, abs_mul]
  calc
    2 * ‖(t : UnitAddCircle)‖ = 2 * |u| := by rw [hu]
    _ ≤ Real.sin (Real.pi * |u|) := harg ▸ hsin_le
    _ ≤ |Real.sin (Real.pi * |u|)| := le_abs_self _
    _ = |Real.sin (Real.pi * t)| := habs_u.trans habs_t

/-- Squared form of Jordan's sine lower bound on `UnitAddCircle`:
`4 * ‖(t : UnitAddCircle)‖ ^ 2 ≤ sin (π * t) ^ 2`. -/
theorem four_mul_norm_unitAddCircle_sq_le_sin_sq (t : ℝ) :
    4 * ‖(t : UnitAddCircle)‖ ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
  nlinarith [t.two_mul_norm_unitAddCircle_le_abs_sin, sq_abs (Real.sin (Real.pi * t)),
    norm_nonneg (t : UnitAddCircle)]

/-- Cosine form of Jordan's sine lower bound on `UnitAddCircle`:
`8 * ‖(t : UnitAddCircle)‖ ^ 2 ≤ 1 - cos (2 * π * t)`. -/
theorem eight_mul_norm_unitAddCircle_sq_le_one_sub_cos (t : ℝ) :
    8 * ‖(t : UnitAddCircle)‖ ^ 2 ≤ 1 - Real.cos (2 * Real.pi * t) := by
  have hc : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  linarith [t.four_mul_norm_unitAddCircle_sq_le_sin_sq]

/-- The cosine of `x` is at most the cosine of the distance from `x` to the nearest multiple of
`2π / k`. For `k = 0` the circle is a copy of `ℝ`, and both sides agree. -/
theorem cos_le_cos_norm_addCircle (x : ℝ) (k : ℕ) :
    Real.cos x ≤ Real.cos ‖(x : AddCircle (2 * Real.pi / k))‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [AddCircle.norm_eq]
  -- Replace `x` by its representative of least absolute value modulo `2π`.
  set y := x - round ((2 * Real.pi)⁻¹ * x) * (2 * Real.pi)
  have hy : |y| ≤ Real.pi := by
    have h := AddCircle.norm_le_half_period (2 * Real.pi) (x := (x : AddCircle (2 * Real.pi)))
      (by positivity)
    rwa [AddCircle.norm_eq, abs_of_nonneg Real.two_pi_pos.le,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h
  have hcos : Real.cos x = Real.cos |y| := by rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi]
  have hxy : (x : AddCircle (2 * Real.pi / k)) = (y : AddCircle (2 * Real.pi / k)) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨round ((2 * Real.pi)⁻¹ * x) * k, ?_⟩
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    simp only [y, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hcos, hxy]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (norm_nonneg _) hy QuotientAddGroup.norm_mk_le_norm

end Real
