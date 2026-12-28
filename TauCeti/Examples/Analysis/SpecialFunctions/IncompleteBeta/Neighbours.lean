/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Neighbours

/-!
# Examples: the incomplete beta kernel at the slopes `(1/3, 1/3)` and `(1/2, t)`

At `s = t = 1/3` the complex slope is `ξ = e^{πi/3}`, with `|ξ| = |1 - ξ| = 1`. The kernel between
vertical neighbours `v` and `v + (0, 1)` is `-1/3` going up and `1/3 - √3/(2π)` going down, so its
two-point determinant at `(0, 0)` and `(0, 1)` is `2/9 - √3/(6π)`. Along a row the kernel is the
discrete sine kernel `sin(πm/3) / (πm)`.

At slope `(1/2, t)` the two-point determinant of the kernel at the adjacent points `(0, 0)` and
`(1, 0)` of a row is `1/4 - 1/π²`.
-/

public section

open Complex
open scoped Real

namespace TauCeti.IncompleteBetaNeighboursExample

private theorem pos : (0 : ℝ) < 1 / 3 := by norm_num

private theorem sum_lt : (1 / 3 : ℝ) + 1 / 3 < 1 := by norm_num

private theorem sin_ratio : Real.sin (π * (1 / 3)) / Real.sin (π * (1 - 1 / 3 - 1 / 3)) = 1 := by
  rw [show (1 : ℝ) - 1 / 3 - 1 / 3 = 1 / 3 by norm_num,
    div_self (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne']

-- At `s = t = 1/3` the complex slope is `e^{πi/3}`.
example : complexSlope (1 / 3) (1 / 3) = exp (↑(π / 3) * I) := by
  rw [complexSlope_def, sin_ratio]
  simp [div_eq_mul_inv, mul_comm]

/-- At `s = t = 1/3` the complex slope has modulus `1`. -/
theorem norm_complexSlope_third : ‖complexSlope (1 / 3) (1 / 3)‖ = 1 := by
  rw [norm_complexSlope pos pos sum_lt, sin_ratio]

/-- At `s = t = 1/3` the complex slope `ξ` satisfies `|1 - ξ| = 1`. -/
theorem norm_one_sub_complexSlope_third : ‖1 - complexSlope (1 / 3) (1 / 3)‖ = 1 := by
  rw [norm_one_sub_complexSlope pos pos sum_lt, sin_ratio]

/-- At `s = t = 1/3` the complex slope has imaginary part `√3 / 2`. -/
theorem im_complexSlope_third : (complexSlope (1 / 3) (1 / 3)).im = √3 / 2 := by
  rw [← norm_mul_sin_arg, norm_complexSlope_third, arg_complexSlope pos pos sum_lt, one_mul,
    show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three]

/-- At slope `(1/3, 1/3)` the kernel going up is `K_ξ(v; v + (0, 1)) = -1/3`. -/
theorem incompleteBetaKernel_third_add_snd_one (v : ℤ × ℤ) :
    incompleteBetaKernel (complexSlope (1 / 3) (1 / 3)) v (v + (0, 1)) = -1 / 3 := by
  rw [incompleteBetaKernel_complexSlope_add_snd_one pos pos sum_lt]
  push_cast
  ring

/-- At slope `(1/3, 1/3)` the kernel going down is `K_ξ(v + (0, 1); v) = 1/3 - √3 / (2π)`. -/
theorem incompleteBetaKernel_third_add_snd_one_left (v : ℤ × ℤ) :
    incompleteBetaKernel (complexSlope (1 / 3) (1 / 3)) (v + (0, 1)) v =
      ((1 / 3 - √3 / (2 * π) : ℝ) : ℂ) := by
  rw [incompleteBetaKernel_complexSlope_add_snd_one_left pos pos sum_lt, im_complexSlope_third]
  congr 1
  field_simp

/-- At slope `(1/3, 1/3)` the determinant of the incomplete beta kernel at the vertical neighbours
`(0, 0)` and `(0, 1)` is `2/9 - √3/(6π)`. -/
theorem det_incompleteBetaKernel_third :
    (Matrix.of fun i j => incompleteBetaKernel (complexSlope (1 / 3) (1 / 3))
      ((![(0, 0), (0, 1)] : Fin 2 → ℤ × ℤ) i) (![(0, 0), (0, 1)] j)).det =
      ((2 / 9 - √3 / (6 * π) : ℝ) : ℂ) := by
  have h₁ := incompleteBetaKernel_third_add_snd_one (0, 0)
  have h₂ := incompleteBetaKernel_third_add_snd_one_left (0, 0)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at h₁ h₂
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    incompleteBetaKernel_complexSlope_self pos pos sum_lt, h₁, h₂]
  push_cast
  field_simp
  ring

-- Along a row the kernel is the discrete sine kernel `sin(πm/3) / (πm)`.
example (v : ℤ × ℤ) {m : ℤ} (hm : m ≠ 0) :
    incompleteBetaKernel (complexSlope (1 / 3) (1 / 3)) v (v + (m, 0)) =
      ((Real.sin (π * m / 3) / (π * m) : ℝ) : ℂ) := by
  rw [incompleteBetaKernel_add_row _ v hm, norm_complexSlope_third, one_zpow, one_mul,
    arg_complexSlope pos pos sum_lt]
  congr 2
  ring_nf

/-! ### A row at `s = 1/2` -/

/-- At slope `(1/2, t)` the determinant of the incomplete beta kernel at two adjacent points of a
row is `1/4 - 1/π²`. -/
theorem det_incompleteBetaKernel_half_row {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) :
    (Matrix.of fun i j => incompleteBetaKernel (complexSlope (1 / 2) t)
      ((![(0, 0), (1, 0)] : Fin 2 → ℤ × ℤ) i) (![(0, 0), (1, 0)] j)).det =
      ((1 / 4 - 1 / π ^ 2 : ℝ) : ℂ) := by
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hst : 1 / 2 + t < 1 := by linarith
  have him := im_complexSlope_pos hs ht hst
  have harg := arg_complexSlope hs ht hst
  have hn : ‖complexSlope (1 / 2) t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
    rw [h, zero_im] at him
    exact him.false
  have h₁ := incompleteBetaKernel_add_row (complexSlope (1 / 2) t) (0, 0) one_ne_zero
  have h₂ := incompleteBetaKernel_add_row (complexSlope (1 / 2) t) (1, 0) (m := -1) (by norm_num)
  rw [harg, Prod.mk_add_mk] at h₁ h₂
  simp only [zero_add, add_zero, add_neg_cancel, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    mul_one, mul_neg, zpow_one, zpow_neg_one, Real.sin_neg, mul_one_div,
    Real.sin_pi_div_two] at h₁ h₂
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    incompleteBetaKernel_complexSlope_self hs ht hst, h₁, h₂]
  rw [← ofReal_mul, ← ofReal_mul]
  have : ‖complexSlope (1 / 2) t‖ / π * (-‖complexSlope (1 / 2) t‖⁻¹ / -π) = 1 / π ^ 2 := by
    field_simp
  rw [this]
  push_cast
  ring

end TauCeti.IncompleteBetaNeighboursExample
