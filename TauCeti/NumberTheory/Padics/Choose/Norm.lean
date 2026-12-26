/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.MahlerBasis
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.Choose.Basic

/-!
# Binomial coefficients of small `p`-adic integers

For a `p`-adic integer `y` the binomial coefficient `binom(y, n) = y (y - 1) ⋯ (y - n + 1) / n!`
is a `p`-adic integer, and it vanishes to first order at `y = 0`:

`‖n‖ ‖binom(y, n)‖ ≤ ‖y‖`   (`PadicInt.norm_natCast_mul_norm_choose_le`),

because `n binom(y, n) = y binom(y - 1, n - 1)`. Its derivative at `y = 0` is `(-1)ʲ / (j + 1)` for
`n = j + 1`, with a quadratic remainder,

`‖binom(y, j + 1) - (-1)ʲ / (j + 1) y‖ ≤ (j + 1)² ‖y‖²`   (`PadicInt.norm_choose_succ_sub_le_sq`).

The second estimate extends `TauCeti.norm_natCast_choose_succ_div_sub_le` from natural numbers to
`ℤ_p` by density. Through the Chu–Vandermonde identity
`binom(x + y, n) = ∑ⱼ binom(y, j) binom(x, n - j)`, these are the estimates that differentiate the
Mahler functions `x ↦ binom(x, n)`, and with them the functions of class `C^r` with `r ≥ 1`.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- **`binom(y, n)` vanishes to first order at `y = 0`**: `‖n‖ ‖binom(y, n)‖ ≤ ‖y‖` for every
`p`-adic integer `y`, since `n binom(y, n) = y binom(y - 1, n - 1)`. -/
theorem norm_natCast_mul_norm_choose_le (y : ℤ_[p]) (n : ℕ) :
    ‖(n : ℤ_[p])‖ * ‖Ring.choose y n‖ ≤ ‖y‖ := by
  rcases n with _ | k
  · simp
  have h := Ring.choose_smul_choose y (show 1 ≤ k + 1 by omega)
  rw [Nat.choose_one_right, Nat.cast_one, Ring.choose_one_right, Nat.add_sub_cancel,
    nsmul_eq_mul] at h
  rw [← norm_mul, h, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _)

/-- The first-order remainder of `binom(y, j + 1)` at `y = 0` is at most the size of its linear
term:
`‖binom(y, j + 1) - (-1)ʲ / (j + 1) y‖ ≤ ‖1 / (j + 1)‖ ‖y‖` for every `p`-adic integer `y`. -/
theorem norm_choose_succ_sub_le (y : ℤ_[p]) (j : ℕ) :
    ‖((Ring.choose y (j + 1) : ℤ_[p]) : ℚ_[p]) - (-1) ^ j / (j + 1) * y‖ ≤
      ‖((j + 1 : ℚ_[p]))⁻¹‖ * ‖y‖ := by
  have hj : 0 < ‖(j + 1 : ℚ_[p])‖ := norm_pos_iff.2 (Nat.cast_add_one_ne_zero j)
  have hc : ‖((-1) ^ j / (j + 1) : ℚ_[p])‖ = ‖((j + 1 : ℚ_[p]))⁻¹‖ := by
    rw [norm_div, norm_inv, norm_pow, norm_neg, norm_one, one_pow, one_div]
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ (by rw [norm_mul, hc, norm_coe]))
  -- `‖j + 1‖ ‖binom(y, j + 1)‖ ≤ ‖y‖`.
  have h := norm_natCast_mul_norm_choose_le y (j + 1)
  have hnorm : ‖((j + 1 : ℕ) : ℤ_[p])‖ = ‖(j + 1 : ℚ_[p])‖ := by simp [norm_def]
  rw [norm_coe, norm_inv, inv_mul_eq_div, le_div_iff₀ hj, mul_comm, ← hnorm]
  exact h

/-- **The derivative of `binom(y, j + 1)` at `y = 0` is `(-1)ʲ / (j + 1)`**, with a quadratic
remainder: `‖binom(y, j + 1) - (-1)ʲ / (j + 1) y‖ ≤ (j + 1)² ‖y‖²` for every `p`-adic integer `y`,
where `(j + 1)²` is a real number, not a norm. -/
theorem norm_choose_succ_sub_le_sq (y : ℤ_[p]) (j : ℕ) :
    ‖((Ring.choose y (j + 1) : ℤ_[p]) : ℚ_[p]) - (-1) ^ j / (j + 1) * y‖ ≤
      (j + 1) ^ 2 * ‖y‖ ^ 2 := by
  have hcoe : Continuous fun z : ℤ_[p] ↦ (z : ℚ_[p]) := continuous_subtypeVal
  refine denseRange_natCast.induction_on y (isClosed_le ?_ ?_) fun N ↦ ?_
  · exact ((hcoe.comp (continuous_choose (j + 1))).sub (continuous_const.mul hcoe)).norm
  · exact continuous_const.mul (continuous_norm.pow 2)
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Ring.choose_zero_succ]
  have hN' : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h := TauCeti.norm_natCast_choose_succ_div_sub_le p (K := ℚ_[p]) hN j
  have heq : ((Ring.choose (N : ℤ_[p]) (j + 1) : ℤ_[p]) : ℚ_[p]) -
      (-1) ^ j / (j + 1) * ((N : ℤ_[p]) : ℚ_[p]) =
      N * ((N.choose (j + 1) : ℚ_[p]) / N - (-1) ^ j / (j + 1)) := by
    rw [Ring.choose_natCast, coe_natCast, coe_natCast]
    field_simp
  rw [heq, norm_mul, norm_def, coe_natCast]
  calc ‖(N : ℚ_[p])‖ * ‖(N.choose (j + 1) : ℚ_[p]) / N - (-1) ^ j / (j + 1)‖
      ≤ ‖(N : ℚ_[p])‖ * ((j + 1) ^ 2 * ‖(N : ℚ_[p])‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = (j + 1) ^ 2 * ‖(N : ℚ_[p])‖ ^ 2 := by ring

end PadicInt
