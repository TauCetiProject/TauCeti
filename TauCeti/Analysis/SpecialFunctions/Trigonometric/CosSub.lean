/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Normed.Group.AddCircle.Trigonometric
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle
import Mathlib.Tactic.Linarith

/-!
# Bounds for a difference of cosines

The solutions of `cos x = cos y` are `x = ±y + 2πm`, `m ∈ ℤ`, and if `sin y ≠ 0` they are simple
zeros of `cos x − cos y`. The bound `|sin y| δ / π ≤ |cos x − cos y|`
(`Real.abs_sin_mul_div_pi_le_abs_cos_sub_cos`), for `δ` a lower bound for the distance of `x` to
these solutions, makes this quantitative. It comes from
`|cos x − cos y| = 2 |sin ((x + y) / 2)| |sin ((x − y) / 2)|`: each factor is at least `δ / π` by
Jordan's inequality, and as the two angles differ by `y`, the larger one is at least `|sin y| / 2`.

Jordan's inequality also bounds the distance to the zeros of cosine: every `x` lies within
`π / 2 * |cos x|` of one (`Real.exists_cos_eq_zero_abs_sub_le`).

For every `x`, the cosine differs from `cos x` by at least `1` somewhere on `(x, x + 2 * π]`
(`Real.exists_mem_Ioc_one_le_abs_cos_sub_cos`).

In the other direction, `|cos (t - φ) - cos t| ≤ η + (1 - cos φ) / (2 η)` for every `η > 0`
(`Real.abs_cos_sub_sub_cos_le`).
-/

public section

namespace Real

/-- If `x` has distance at least `δ` from every multiple of `π`, then `2δ/π ≤ |sin x|`. -/
theorem two_mul_div_pi_le_abs_sin {x δ : ℝ} (h : ∀ m : ℤ, δ ≤ |x - π * m|) :
    2 * δ / π ≤ |sin x| := by
  have hj := two_mul_norm_unitAddCircle_le_abs_sin (x / π)
  rw [mul_div_cancel₀ _ pi_ne_zero, UnitAddCircle.norm_eq] at hj
  refine le_trans ?_ hj
  have hx : x - π * round (x / π) = π * (x / π - round (x / π)) := by
    rw [mul_sub, mul_div_cancel₀ _ pi_ne_zero]
  have := h (round (x / π))
  rw [hx, abs_mul, abs_of_pos pi_pos] at this
  rw [div_le_iff₀ pi_pos]
  linarith

/-- Every real number `x` lies within `π / 2 * |cos x|` of a zero of cosine. -/
theorem exists_cos_eq_zero_abs_sub_le (x : ℝ) :
    ∃ y, cos y = 0 ∧ |x - y| ≤ π / 2 * |cos x| := by
  have h := two_mul_norm_unitAddCircle_le_abs_sin ((x - π / 2) / π)
  rw [mul_div_cancel₀ _ pi_ne_zero, UnitAddCircle.norm_eq, sin_sub_pi_div_two, abs_neg] at h
  set n := round ((x - π / 2) / π)
  refine ⟨π / 2 + n * π, by rw [add_comm, cos_add_pi_div_two, sin_int_mul_pi, neg_zero], ?_⟩
  have hx : x - (π / 2 + n * π) = π * ((x - π / 2) / π - n) := by
    field_simp
    ring
  rw [hx, abs_mul, abs_of_pos pi_pos]
  linarith [mul_le_mul_of_nonneg_left h pi_pos.le]

/-- **A lower bound for `|cos x − cos y|`.** If `x` has distance at least `δ` from every solution
`±y + 2πm`, `m ∈ ℤ`, of `cos x = cos y`, then `|sin y| δ / π ≤ |cos x − cos y|`. -/
theorem abs_sin_mul_div_pi_le_abs_cos_sub_cos {x y δ : ℝ}
    (hsub : ∀ m : ℤ, δ ≤ |x - y - 2 * π * m|) (hadd : ∀ m : ℤ, δ ≤ |x + y - 2 * π * m|) :
    |sin y| * δ / π ≤ |cos x - cos y| := by
  have half {z : ℝ} (hz : ∀ m : ℤ, δ ≤ |z - 2 * π * m|) : δ / π ≤ |sin (z / 2)| := by
    have := two_mul_div_pi_le_abs_sin (x := z / 2) (δ := δ / 2) fun m => by
      rw [show z / 2 - π * m = (z - 2 * π * m) / 2 by ring, abs_div, abs_two]
      exact div_le_div_of_nonneg_right (hz m) zero_le_two
    rwa [mul_div_cancel₀ _ two_ne_zero] at this
  have ha := half hadd
  have hb := half hsub
  have hs : |sin y| ≤ |sin ((x + y) / 2)| + |sin ((x - y) / 2)| := by
    rw [show y = (x + y) / 2 - (x - y) / 2 by ring, sin_sub,
      show (x + y) / 2 - (x - y) / 2 = y by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  rw [cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two, mul_div_assoc]
  rcases le_or_gt (δ / π) 0 with hδ | hδ
  · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hδ).trans (by positivity)
  · nlinarith [mul_le_mul_of_nonneg_right hs hδ.le,
      mul_le_mul_of_nonneg_left hb (abs_nonneg (sin ((x + y) / 2))),
      mul_le_mul_of_nonneg_right ha (abs_nonneg (sin ((x - y) / 2)))]

/-- **An upper bound for a difference of cosines**, linear in `1 - cos φ`: for every `η > 0`,
`|cos (t - φ) - cos t| ≤ η + (1 - cos φ) / (2 η)`. -/
theorem abs_cos_sub_sub_cos_le {η : ℝ} (hη : 0 < η) (t φ : ℝ) :
    |cos (t - φ) - cos t| ≤ η + (1 - cos φ) / (2 * η) := by
  -- The left side is at most `2 * |sin (φ / 2)|`, and `4 * η * x ≤ 4 * η ^ 2 + x ^ 2`.
  have hsq : (cos (t - φ) - cos t) ^ 2 ≤ 2 * (1 - cos φ) := by
    have h := TauCeti.sin_half_sq φ
    rw [cos_sub_cos, sub_sub_cancel_left, neg_div, sin_neg]
    nlinarith [sin_sq_le_one ((t - φ + t) / 2), sq_nonneg (sin (φ / 2))]
  have h4 : 4 * η * |cos (t - φ) - cos t| ≤ 4 * η * (η + (1 - cos φ) / (2 * η)) := by
    have : 4 * η * (η + (1 - cos φ) / (2 * η)) = 4 * η ^ 2 + 2 * (1 - cos φ) := by
      field_simp
      ring
    nlinarith [sq_nonneg (|cos (t - φ) - cos t| - 2 * η), sq_abs (cos (t - φ) - cos t)]
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- On `(x, x + 2 * π]` the cosine takes a value that differs from `cos x` by at least `1`. -/
theorem exists_mem_Ioc_one_le_abs_cos_sub_cos (x : ℝ) :
    ∃ y ∈ Set.Ioc x (x + 2 * π), 1 ≤ |cos y - cos x| := by
  rcases le_total (cos x) 0 with h | h
  · obtain ⟨y, hy, hcy⟩ := cos_periodic.exists_mem_Ioc two_pi_pos 0 x
    rw [cos_zero] at hcy
    exact ⟨y, hy, le_abs.2 (.inl (by linarith))⟩
  · obtain ⟨y, hy, hcy⟩ := cos_periodic.exists_mem_Ioc two_pi_pos π x
    rw [cos_pi] at hcy
    exact ⟨y, hy, le_abs.2 (.inr (by linarith))⟩

end Real
