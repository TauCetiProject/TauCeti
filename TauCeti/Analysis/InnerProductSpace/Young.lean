/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Young's inequality for inner products

In an inner product space over `𝕜 = ℝ` or `ℂ`, for every weight `ε > 0`,

`2 re ⟪x, y⟫ ≤ ε ‖x‖² + ε⁻¹ ‖y‖²`.

This is the inner-product form of Mathlib's weighted Young inequality `two_mul_le_add_mul_sq`,
obtained from it through the Cauchy-Schwarz inequality `re ⟪x, y⟫ ≤ ‖x‖ ‖y‖`. It is the form used
to absorb a cross term into a positive quadratic term, as in energy estimates for elliptic
equations with first-order terms.

## Main declarations

* `TauCeti.two_mul_re_inner_le_add_mul_norm_sq`: the weighted Young inequality above.
* `TauCeti.abs_two_mul_mul_re_inner_le`: the bound `|2 a re ⟪x, y⟫| ≤ ‖x‖ (ε a² + ε⁻¹ ‖y‖²)` for a
  scalar `a`.
* `TauCeti.two_mul_re_inner_le_of_norm_le_mul_add_norm`: if `‖b‖ ≤ β (1 + ‖x‖)`, then
  `2 re ⟪x, b⟫ ≤ 3 β (1 + ‖x‖²)`, the cross-term bound for a vector field with linear growth.
* `TauCeti.abs_two_mul_inner_sub_two_mul_inner_le`: a bound for the absolute difference of
  two real inner products in terms of the squared norms of two vectors.
-/

public section

namespace TauCeti

open RCLike
open scoped InnerProductSpace

variable {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Young's inequality for inner products**: for every weight `ε > 0`,
`2 re ⟪x, y⟫ ≤ ε ‖x‖² + ε⁻¹ ‖y‖²`. -/
theorem two_mul_re_inner_le_add_mul_norm_sq (x y : F) {ε : ℝ} (hε : 0 < ε) :
    2 * re ⟪x, y⟫_𝕜 ≤ ε * ‖x‖ ^ 2 + ε⁻¹ * ‖y‖ ^ 2 :=
  (mul_le_mul_of_nonneg_left (re_inner_le_norm x y) zero_le_two).trans <| by
    simpa only [mul_assoc] using two_mul_le_add_mul_sq hε

/-- **Young's inequality for a scalar multiple of an inner product**: for every weight `ε > 0`,
`|2 a re ⟪x, y⟫| ≤ ‖x‖ (ε a² + ε⁻¹ ‖y‖²)`. It bounds a cross term by the quadratic form
`ε a² + ε⁻¹ ‖y‖²` in the pair `(a, y)`. -/
theorem abs_two_mul_mul_re_inner_le (a : ℝ) (x y : F) {ε : ℝ} (hε : 0 < ε) :
    |2 * a * re ⟪x, y⟫_𝕜| ≤ ‖x‖ * (ε * a ^ 2 + ε⁻¹ * ‖y‖ ^ 2) := by
  have h₁ : |re ⟪x, y⟫_𝕜| ≤ ‖x‖ * ‖y‖ := (abs_re_le_norm _).trans (norm_inner_le_norm x y)
  have h₂ : 2 * |a| * ‖y‖ ≤ ε * a ^ 2 + ε⁻¹ * ‖y‖ ^ 2 := by
    simpa only [sq_abs] using two_mul_le_add_mul_sq (a := |a|) (b := ‖y‖) hε
  calc |2 * a * re ⟪x, y⟫_𝕜| = 2 * |a| * |re ⟪x, y⟫_𝕜| := by rw [abs_mul, abs_mul, abs_two]
    _ ≤ 2 * |a| * (‖x‖ * ‖y‖) := by gcongr
    _ = ‖x‖ * (2 * |a| * ‖y‖) := by ring
    _ ≤ _ := by gcongr

/-- **The cross term of a vector field with linear growth**: if `‖b‖ ≤ β (1 + ‖x‖)`, then
`2 re ⟪x, b⟫ ≤ 3 β (1 + ‖x‖²)`. This follows from the Cauchy-Schwarz inequality and the unweighted
Young inequality `2 ‖x‖ ≤ 1 + ‖x‖²`; it bounds the drift term of `1 + ‖x‖²` in Lyapunov and
barrier arguments. -/
theorem two_mul_re_inner_le_of_norm_le_mul_add_norm {x b : F} {β : ℝ}
    (hb : ‖b‖ ≤ β * (1 + ‖x‖)) : 2 * re ⟪x, b⟫_𝕜 ≤ 3 * β * (1 + ‖x‖ ^ 2) := by
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left ((norm_nonneg b).trans hb) (by positivity)
  have h := (re_inner_le_norm (𝕜 := 𝕜) x b).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg x))
  nlinarith [mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖x‖ 1) hβ, mul_nonneg hβ (sq_nonneg ‖x‖)]

/-- If `|⟪z, y⟫| ≤ C ‖x‖ ‖y‖` with `C ≥ -1`, then the absolute difference of
`2 ⟪y, x⟫` and `2 ⟪z, y⟫` is at most `(1 + C) (‖x‖² + ‖y‖²)`. -/
theorem abs_two_mul_inner_sub_two_mul_inner_le {G : Type*} [SeminormedAddCommGroup G]
    [InnerProductSpace ℝ G] {x y z : G} {C : ℝ} (hC : -1 ≤ C)
    (h : |inner ℝ z y| ≤ C * ‖x‖ * ‖y‖) :
    |2 * inner ℝ y x - 2 * inner ℝ z y| ≤ (1 + C) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  calc
    _ ≤ 2 * (‖y‖ * ‖x‖) + 2 * (C * ‖x‖ * ‖y‖) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      gcongr
      exact abs_real_inner_le_norm _ _
    _ = (1 + C) * (2 * ‖x‖ * ‖y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (two_mul_le_add_sq _ _) (by linarith only [hC])

end TauCeti
