/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Cauchy-Schwarz defects in terms of the norm of a sum

In a real inner product space, write `a = ‖x‖`, `b = ‖y‖` and `c = ‖x + y‖`. The defects
`a b - ⟪x, y⟫` and `a b + ⟪x, y⟫` of the Cauchy-Schwarz inequality factor through the triangle
with sides `a`, `b`, `c`:

* `2 (a b - ⟪x, y⟫) = (a + b + c) (a + b - c)`,
* `2 (a b + ⟪x, y⟫) = (c + a - b) (c - a + b)`,
* `‖a y - b x‖² = a b (a + b + c) (a + b - c)`,

so the Gram defect `a² b² - ⟪x, y⟫²`, the square of the area of the parallelogram spanned by `x`
and `y`, is a quarter of the product of the four factors. With the triangle inequalities
`|a - b| ≤ c ≤ a + b` this gives the bounds

* `a² b² - ⟪x, y⟫² ≤ 4 a b c (a + b - c)`,
* `a² b² - ⟪x, y⟫² ≤ 2 a b c (c - |a - b|)`.

Let `x, y` be the spatial frequencies of two waves on the light cone. Up to a sign from the
Fourier transform, the symbol of the null form `Q₀` is the minus defect `a b - ⟪x, y⟫` when the
two temporal frequencies are on the same sheet of the cone, and the plus defect `a b + ⟪x, y⟫`
when they are on opposite sheets. For a same-sheet pair, `a + b - c` is comparable to
`min(a, b)` times the square of the angle between `x` and `y`.

## Main statements

* `TauCeti.two_mul_norm_mul_norm_sub_inner`, `TauCeti.two_mul_norm_mul_norm_add_inner`: the two
  defects as products.
* `TauCeti.norm_norm_smul_sub_norm_smul_sq`: the squared norm of `‖x‖ • y - ‖y‖ • x`.
* `TauCeti.four_mul_norm_sq_mul_norm_sq_sub_inner_sq`: four times the Gram defect as the product of
  the four factors.
* `TauCeti.norm_sq_mul_norm_sq_sub_inner_sq_le_four_mul_norm_add_norm_sub_norm_add`,
  `TauCeti.norm_sq_mul_norm_sq_sub_inner_sq_le_two_mul_norm_add_sub_abs`:
  the two bounds of the Gram defect.

## References

* Foschi and Klainerman, Ann. Sci. École Norm. Sup. (4) 33 (2000) 211-274, Lemma 13.2,
  (70)-(75), p. 250, with the identities on p. 251.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `2 (‖x‖ ‖y‖ - ⟪x, y⟫) = (‖x‖ + ‖y‖ + ‖x + y‖) (‖x‖ + ‖y‖ - ‖x + y‖)`. -/
theorem two_mul_norm_mul_norm_sub_inner (x y : F) :
    2 * (‖x‖ * ‖y‖ - ⟪x, y⟫) = (‖x‖ + ‖y‖ + ‖x + y‖) * (‖x‖ + ‖y‖ - ‖x + y‖) := by
  linear_combination norm_add_sq_real x y

/-- `2 (‖x‖ ‖y‖ + ⟪x, y⟫) = (‖x + y‖ + ‖x‖ - ‖y‖) (‖x + y‖ - ‖x‖ + ‖y‖)`. -/
theorem two_mul_norm_mul_norm_add_inner (x y : F) :
    2 * (‖x‖ * ‖y‖ + ⟪x, y⟫) = (‖x + y‖ + ‖x‖ - ‖y‖) * (‖x + y‖ - ‖x‖ + ‖y‖) := by
  linear_combination (-1 : ℝ) * norm_add_sq_real x y

/-- `‖‖x‖ • y - ‖y‖ • x‖² = ‖x‖ ‖y‖ (‖x‖ + ‖y‖ + ‖x + y‖) (‖x‖ + ‖y‖ - ‖x + y‖)`. -/
theorem norm_norm_smul_sub_norm_smul_sq (x y : F) :
    ‖‖x‖ • y - ‖y‖ • x‖ ^ 2 =
      ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖ + ‖x + y‖) * (‖x‖ + ‖y‖ - ‖x + y‖) := by
  have hi : ⟪‖x‖ • y, ‖y‖ • x⟫ = ‖x‖ * ‖y‖ * ⟪x, y⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    ring
  rw [norm_sub_sq_real, hi, norm_smul, norm_smul, norm_norm, norm_norm]
  linear_combination (‖x‖ * ‖y‖) * two_mul_norm_mul_norm_sub_inner x y

/-- Four times the Gram defect `‖x‖² ‖y‖² - ⟪x, y⟫²` is the product
`(a + b + c) (a + b - c) (c + a - b) (c - a + b)` with `a = ‖x‖`, `b = ‖y‖`, `c = ‖x + y‖`. -/
theorem four_mul_norm_sq_mul_norm_sq_sub_inner_sq (x y : F) :
    4 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) =
      (‖x‖ + ‖y‖ + ‖x + y‖) * (‖x‖ + ‖y‖ - ‖x + y‖) *
        ((‖x + y‖ + ‖x‖ - ‖y‖) * (‖x + y‖ - ‖x‖ + ‖y‖)) := by
  linear_combination (2 * (‖x‖ * ‖y‖ + ⟪x, y⟫)) * two_mul_norm_mul_norm_sub_inner x y +
    ((‖x‖ + ‖y‖ + ‖x + y‖) * (‖x‖ + ‖y‖ - ‖x + y‖)) * two_mul_norm_mul_norm_add_inner x y

/-- The Gram defect is at most `4 ‖x‖ ‖y‖ ‖x + y‖ (‖x‖ + ‖y‖ - ‖x + y‖)`. -/
theorem norm_sq_mul_norm_sq_sub_inner_sq_le_four_mul_norm_add_norm_sub_norm_add (x y : F) :
    ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 ≤
      4 * (‖x‖ * ‖y‖ * ‖x + y‖ * (‖x‖ + ‖y‖ - ‖x + y‖)) := by
  have hfac := four_mul_norm_sq_mul_norm_sq_sub_inner_sq x y
  have hab : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have hx : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := norm_le_add_norm_add x y
  have hy : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := norm_le_add_norm_add' x y
  set a := ‖x‖
  set b := ‖y‖
  set c := ‖x + y‖
  have ha : 0 ≤ a := norm_nonneg x
  have hb : 0 ≤ b := norm_nonneg y
  -- `D = (c + a - b) (c - a + b)` is at most `4 b c` and at most `4 a c`
  have hDb : (c + a - b) * (c - a + b) ≤ (2 * c) * (2 * b) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hDa : (c + a - b) * (c - a + b) ≤ (2 * a) * (2 * c) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hD : 0 ≤ (c + a - b) * (c - a + b) := mul_nonneg (by linarith) (by linarith)
  have hS : (a + b + c) * ((c + a - b) * (c - a + b)) ≤ 16 * (a * b * c) := by
    nlinarith [mul_le_mul_of_nonneg_right (show a + b + c ≤ 2 * a + 2 * b by linarith) hD,
      mul_le_mul_of_nonneg_left hDb ha, mul_le_mul_of_nonneg_left hDa hb]
  nlinarith [mul_le_mul_of_nonneg_left hS (show 0 ≤ a + b - c by linarith)]

/-- The Gram defect is at most `2 ‖x‖ ‖y‖ ‖x + y‖ (‖x + y‖ - |‖x‖ - ‖y‖|)`. -/
theorem norm_sq_mul_norm_sq_sub_inner_sq_le_two_mul_norm_add_sub_abs (x y : F) :
    ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 ≤
      2 * (‖x‖ * ‖y‖ * ‖x + y‖ * (‖x + y‖ - |‖x‖ - ‖y‖|)) := by
  have hfac := four_mul_norm_sq_mul_norm_sq_sub_inner_sq x y
  have hab : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have hx : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := norm_le_add_norm_add x y
  have hy : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := norm_le_add_norm_add' x y
  set a := ‖x‖
  set b := ‖y‖
  set c := ‖x + y‖
  have ha : 0 ≤ a := norm_nonneg x
  have hb : 0 ≤ b := norm_nonneg y
  have hd : |a - b| ≤ c := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hsq : (c + a - b) * (c - a + b) = (c - |a - b|) * (c + |a - b|) := by
    linear_combination sq_abs (a - b)
  -- `(a + b + c) (a + b - c) = (a + b)² - c² ≤ 4 a b` since `|a - b| ≤ c`
  have hP : (a + b + c) * (a + b - c) ≤ 4 * (a * b) := by
    nlinarith [sq_abs (a - b), abs_nonneg (a - b), mul_le_mul hd hd (abs_nonneg _) (by linarith)]
  have hP0 : 0 ≤ (a + b + c) * (a + b - c) := mul_nonneg (by linarith) (by linarith)
  have hg : 0 ≤ c - |a - b| := by linarith
  have hk : (c - |a - b|) * (c + |a - b|) ≤ (c - |a - b|) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hg
  have hk0 : 0 ≤ (c - |a - b|) * (c + |a - b|) := mul_nonneg hg (by linarith [abs_nonneg (a - b)])
  rw [hsq] at hfac
  nlinarith [mul_le_mul hP hk hk0 (by nlinarith [mul_nonneg ha hb])]

end TauCeti
