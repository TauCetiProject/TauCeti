/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.IncompleteBeta
import TauCeti.Examples.Analysis.SpecialFunctions.IncompleteBeta.Neighbours

/-!
# Checks: the lozenge kernel and the incomplete beta kernel

* At the slope `(1/3, 1/3)` the sine weights are uniform up to a factor, `|ξ| = |1 − ξ| = 1`, and
  the comparison reduces to signs: `G(0, −2) = −K_ξ(v₂; v₁)` and `G(0, 0) = −K_ξ(v₁; v₂)` for
  `v₁ = (0, 0)`, `v₂ = (0, 1)`. The two-point determinant of either kernel is `2/9 − √3/(6π)`.
* At a general slope `(s, t)`, with `s, t > 0` and `s + t < 1`, the factor is not a sign:
  `w₁ G_w(0, −2)`, `w₁ G_w(−2, −1)` and `w₁ G_w(−1, −2)` are the products of `K_ξ((0, 1); (0, 0))`,
  `K_ξ((2, 0); (0, 0))` and `K_ξ((1, 1); (0, 0))` with the factors `−1/|1 − ξ|`, `|ξ|²` and
  `|ξ|/|1 − ξ|`. The kernel entries can vanish, as the second does for `s = 1/2`.
-/

public section

noncomputable section

open Complex TauCeti.IncompleteBetaNeighboursExample
open scoped Real

namespace TauCeti.Examples.LozengeIncompleteBeta

/-! ### The slope `(1/3, 1/3)` -/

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

/-- The two-point determinant of the lozenge kernel of uniform weights at `(0, 0)` and `(0, 1)` is
`2/9 − √3/(6π)`, that of the incomplete beta kernel at slope `(1/3, 1/3)`. -/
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

/-- `w₁ G_w(0, −2) = −|1 − ξ|⁻¹ K_ξ((0, 1); (0, 0))` for the sine weights of a slope `(s, t)` with
`s, t > 0` and `s + t < 1`. -/
theorem sin_mul_lozengeKernel_zero_neg_two (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    (Real.sin (π * s) : ℂ) * lozengeKernel (Real.sin (π * s)) (Real.sin (π * t))
        (Real.sin (π * (1 - s - t))) (0, -2) =
      -(‖1 - complexSlope s t‖ : ℂ)⁻¹ *
        incompleteBetaKernel (complexSlope s t) (0, 1) (0, 0) := by
  simpa using sin_mul_lozengeKernel_eq_mul_incompleteBetaKernel hs ht hst (0, 0) (0, 1)

/-- `w₁ G_w(−2, −1) = |ξ|² K_ξ((2, 0); (0, 0))` for the sine weights of a slope `(s, t)` with
`s, t > 0` and `s + t < 1`. -/
theorem sin_mul_lozengeKernel_neg_two_neg_one (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    (Real.sin (π * s) : ℂ) * lozengeKernel (Real.sin (π * s)) (Real.sin (π * t))
        (Real.sin (π * (1 - s - t))) (-2, -1) =
      (‖complexSlope s t‖ : ℂ) ^ 2 * incompleteBetaKernel (complexSlope s t) (2, 0) (0, 0) := by
  simpa [zpow_ofNat] using sin_mul_lozengeKernel_eq_mul_incompleteBetaKernel hs ht hst (0, 0) (2, 0)

/-- `w₁ G_w(−1, −2) = (|ξ| / |1 − ξ|) K_ξ((1, 1); (0, 0))` for the sine weights of a slope `(s, t)`
with `s, t > 0` and `s + t < 1`. -/
theorem sin_mul_lozengeKernel_neg_one_neg_two (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    (Real.sin (π * s) : ℂ) * lozengeKernel (Real.sin (π * s)) (Real.sin (π * t))
        (Real.sin (π * (1 - s - t))) (-1, -2) =
      (‖complexSlope s t‖ / ‖1 - complexSlope s t‖ : ℂ) *
        incompleteBetaKernel (complexSlope s t) (1, 1) (0, 0) := by
  simpa [div_eq_mul_inv] using
    sin_mul_lozengeKernel_eq_mul_incompleteBetaKernel hs ht hst (0, 0) (1, 1)

end Factors

end TauCeti.Examples.LozengeIncompleteBeta
