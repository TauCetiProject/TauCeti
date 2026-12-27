/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.IncompleteBeta
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Neighbours
import TauCeti.Examples.Analysis.SpecialFunctions.IncompleteBeta.Neighbours
import TauCeti.Examples.Combinatorics.Tiling.Lozenge.KernelAngles

/-!
# Checks: the lozenge kernel and the incomplete beta kernel

* At the slope `(1/3, 1/3)` the sine weights are uniform up to a factor, `|ξ| = |1 − ξ| = 1`, and
  the comparison reduces to signs: `G(0, −2) = −K_ξ(v₂; v₁)` and `G(0, 0) = −K_ξ(v₁; v₂)` for
  `v₁ = (0, 0)`, `v₂ = (0, 1)`. The two-point determinant of either kernel is `2/9 − √3/(6π)`.
* At a general slope the factor is not a sign: the ratios `w₁ G_w(0, −2) / K_ξ((0, 1); (0, 0))`,
  `w₁ G_w(−2, −1) / K_ξ((2, 0); (0, 0))` and `w₁ G_w(−1, −2) / K_ξ((1, 1); (0, 0))` are
  `−1/|1 − ξ|`, `|ξ|²` and `|ξ|/|1 − ξ|`.
* At slope `(1/2, t)` two adjacent type-1 lozenges of a row have determinant `1/4 − 1/π²`.
-/

public section

noncomputable section

open Complex TauCeti.IncompleteBetaNeighboursExample
open scoped Real

namespace TauCeti.Examples.LozengeIncompleteBeta

/-! ### The slope `(1/3, 1/3)` -/

/-- `|1 − ξ(1/3, 1/3)| = 1`. -/
theorem norm_one_sub_complexSlope_third : ‖1 - complexSlope (1 / 3) (1 / 3)‖ = 1 := by
  rw [norm_one_sub_complexSlope (by norm_num) (by norm_num) (by norm_num),
    show (1 : ℝ) - 1 / 3 - 1 / 3 = 1 / 3 by norm_num, mul_one_div, Real.sin_pi_div_three]
  exact div_self (by positivity)

/-- For uniform weights and `ξ = ξ(1/3, 1/3)` the comparison is the conjugation by `(−1)^{x+y}`. -/
theorem lozengeKernel_one_one_one_eq (u v : ℤ × ℤ) :
    lozengeKernel 1 1 1 (u - v - (0, 1)) =
      (-1) ^ ((u.1 - v.1) + (u.2 - v.2)) *
        incompleteBetaKernel (complexSlope (1 / 3) (1 / 3)) v u := by
  have h := mul_lozengeKernel_eq_mul_incompleteBetaKernel (ξ := complexSlope (1 / 3) (1 / 3))
    (w₁ := 1) (w₂ := 1) (im_complexSlope_pos (by norm_num) (by norm_num) (by norm_num)) one_pos
    (by rw [norm_one_sub_complexSlope_third, one_mul]) (by rw [norm_complexSlope_third, one_mul])
    u v
  simpa only [norm_complexSlope_third, norm_one_sub_complexSlope_third, ofReal_one, one_zpow,
    one_mul, mul_one] using h

/-- `G(0, −2) = −K_ξ((0, 1); (0, 0))` at slope `(1/3, 1/3)`. -/
theorem lozengeKernel_one_one_one_zero_neg_two_eq :
    lozengeKernel 1 1 1 (0, -2) =
      -incompleteBetaKernel (complexSlope (1 / 3) (1 / 3)) (0, 1) (0, 0) := by
  simpa using lozengeKernel_one_one_one_eq (0, 0) (0, 1)

/-- `G(0, 0) = −K_ξ((0, 0); (0, 1))` at slope `(1/3, 1/3)`. -/
theorem lozengeKernel_one_one_one_zero_eq :
    lozengeKernel 1 1 1 0 =
      -incompleteBetaKernel (complexSlope (1 / 3) (1 / 3)) (0, 0) (0, 1) := by
  simpa using lozengeKernel_one_one_one_eq (0, 1) (0, 0)

/-- The two-point determinant of the incomplete beta kernel at `(0, 0)` and `(0, 1)`, at slope
`(1/3, 1/3)`, is `2/9 − √3/(6π)`. -/
theorem det_incompleteBetaKernel_third :
    (Matrix.of fun i j => incompleteBetaKernel (complexSlope (1 / 3) (1 / 3))
      ((![(0, 0), (0, 1)] : Fin 2 → ℤ × ℤ) i) (![(0, 0), (0, 1)] j)).det =
      ((2 / 9 - √3 / (6 * π) : ℝ) : ℂ) := by
  have hs : (0 : ℝ) < 1 / 3 := by norm_num
  have hst : (1 : ℝ) / 3 + 1 / 3 < 1 := by norm_num
  have hself (v : ℤ × ℤ) :
      incompleteBetaKernel (complexSlope (1 / 3) (1 / 3)) v v = 1 / 3 := by
    have him := im_complexSlope_pos hs hs hst
    rw [incompleteBetaKernel_self (mem_slitPlane_iff.2 (Or.inr him.ne')),
      arg_complexSlope hs hs hst]
    push_cast
    field_simp
  have h₁ := lozengeKernel_one_one_one_zero_eq
  have h₂ := lozengeKernel_one_one_one_zero_neg_two_eq
  rw [LozengeKernelAngles.lozengeKernel_one_one_one_zero] at h₁
  rw [LozengeKernelAngles.lozengeKernel_one_one_one_zero_neg_two] at h₂
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hself]
  rw [← neg_eq_iff_eq_neg.2 h₁, ← neg_eq_iff_eq_neg.2 h₂]
  push_cast
  field_simp
  ring

/-- The same two-point determinant for the lozenge kernel of uniform weights. -/
theorem det_lozengeKernel_one_one_one :
    (Matrix.of fun i j => lozengeKernel 1 1 1
      ((![(0, 0), (0, 1)] : Fin 2 → ℤ × ℤ) i - ![(0, 0), (0, 1)] j - (0, 1))).det =
      ((2 / 9 - √3 / (6 * π) : ℝ) : ℂ) := by
  have h := pow_card_mul_det_lozengeKernel_eq_det_incompleteBetaKernel
    (ξ := complexSlope (1 / 3) (1 / 3)) (w₁ := 1) (w₂ := 1)
    (im_complexSlope_pos (by norm_num) (by norm_num) (by norm_num)) one_pos
    (by rw [norm_one_sub_complexSlope_third, one_mul]) (by rw [norm_complexSlope_third, one_mul])
    (![(0, 0), (0, 1)] : Fin 2 → ℤ × ℤ)
  rw [ofReal_one, one_pow, one_mul] at h
  rw [h, det_incompleteBetaKernel_third]

/-! ### The conjugating factors at a general slope -/

section Factors

variable {s t : ℝ}

/-- `w₁ G_w(0, −2) = −|1 − ξ|⁻¹ K_ξ((0, 1); (0, 0))` for the sine weights. -/
theorem sin_mul_lozengeKernel_zero_neg_two (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    (Real.sin (π * s) : ℂ) * lozengeKernel (Real.sin (π * s)) (Real.sin (π * t))
        (Real.sin (π * (1 - s - t))) (0, -2) =
      -(‖1 - complexSlope s t‖ : ℂ)⁻¹ *
        incompleteBetaKernel (complexSlope s t) (0, 1) (0, 0) := by
  simpa using sin_mul_lozengeKernel_eq_mul_incompleteBetaKernel hs ht hst (0, 0) (0, 1)

/-- `w₁ G_w(−2, −1) = |ξ|² K_ξ((2, 0); (0, 0))` for the sine weights. -/
theorem sin_mul_lozengeKernel_neg_two_neg_one (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    (Real.sin (π * s) : ℂ) * lozengeKernel (Real.sin (π * s)) (Real.sin (π * t))
        (Real.sin (π * (1 - s - t))) (-2, -1) =
      (‖complexSlope s t‖ : ℂ) ^ 2 * incompleteBetaKernel (complexSlope s t) (2, 0) (0, 0) := by
  simpa [zpow_ofNat] using sin_mul_lozengeKernel_eq_mul_incompleteBetaKernel hs ht hst (0, 0) (2, 0)

/-- `w₁ G_w(−1, −2) = (|ξ| / |1 − ξ|) K_ξ((1, 1); (0, 0))` for the sine weights. -/
theorem sin_mul_lozengeKernel_neg_one_neg_two (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    (Real.sin (π * s) : ℂ) * lozengeKernel (Real.sin (π * s)) (Real.sin (π * t))
        (Real.sin (π * (1 - s - t))) (-1, -2) =
      (‖complexSlope s t‖ / ‖1 - complexSlope s t‖ : ℂ) *
        incompleteBetaKernel (complexSlope s t) (1, 1) (0, 0) := by
  simpa [div_eq_mul_inv] using
    sin_mul_lozengeKernel_eq_mul_incompleteBetaKernel hs ht hst (0, 0) (1, 1)

end Factors

/-! ### A row at `s = 1/2` -/

/-- At slope `(1/2, t)` the determinant of the incomplete beta kernel at two adjacent points of a
row is `1/4 − 1/π²`. -/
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
  have hself (v : ℤ × ℤ) : incompleteBetaKernel (complexSlope (1 / 2) t) v v = 1 / 2 := by
    rw [incompleteBetaKernel_self (mem_slitPlane_iff.2 (Or.inr him.ne')), harg]
    push_cast
    field_simp
  have h₁ := incompleteBetaKernel_add_row (complexSlope (1 / 2) t) (0, 0) one_ne_zero
  have h₂ := incompleteBetaKernel_add_row (complexSlope (1 / 2) t) (1, 0) (m := -1) (by norm_num)
  rw [harg, Prod.mk_add_mk] at h₁ h₂
  simp only [zero_add, add_zero, add_neg_cancel, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    mul_one, mul_neg, zpow_one, zpow_neg_one, Real.sin_neg, mul_one_div,
    Real.sin_pi_div_two] at h₁ h₂
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hself,
    h₁, h₂]
  rw [← ofReal_mul]
  have : ‖complexSlope (1 / 2) t‖ / π * (-‖complexSlope (1 / 2) t‖⁻¹ / -π) = 1 / π ^ 2 := by
    field_simp
  rw [this]
  push_cast
  ring

end TauCeti.Examples.LozengeIncompleteBeta
