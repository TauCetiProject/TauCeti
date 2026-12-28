/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Factorial quotients in `ℝ≥0∞`

`ENNReal.factorial_mul_inv_cancel` cancels a factorial with its inverse.
`ENNReal.div_factorial_succ_mul` cancels the last factor of a factorial denominator,
`ENNReal.inv_factorial_mul_factorial_pred_mul` evaluates `(1 / (f e)!) (f e - 1)! e` as `1 / f`, and
`ENNReal.inv_pow_mul_factorial_mul_choose` splits the normalization `1 / (a ^ n n!)` of a count
of labelled objects of size `n`, multiplied by the binomial coefficient `C(n, k)`, into the
normalizations in sizes `k` and `n - k`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- A factorial cancels its inverse in `ℝ≥0∞`. -/
@[simp]
theorem factorial_mul_inv_cancel (n : ℕ) :
    (n.factorial : ℝ≥0∞) * (n.factorial : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 n.factorial_ne_zero) (ENNReal.natCast_ne_top _)

/-- Multiplying a quotient by `n + 1` cancels the last factor of its factorial denominator. -/
theorem div_factorial_succ_mul (c : ℝ≥0∞) (n : ℕ) :
    c / ((n + 1).factorial : ℝ≥0∞) * (n + 1 : ℝ≥0∞) = c / n.factorial := by
  rw [← ENNReal.mul_div_right_comm, mul_comm c, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one, ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)]

/-- `(1 / n!) · (n - 1)! · e = 1 / f` for `n = f e` positive. -/
theorem inv_factorial_mul_factorial_pred_mul {f e : ℕ} (h : f * e ≠ 0) :
    ((f * e).factorial : ℝ≥0∞)⁻¹ * ((f * e - 1).factorial * e) = (f : ℝ≥0∞)⁻¹ := by
  have hfac : ((f * e).factorial : ℝ≥0∞) = f * ((f * e - 1).factorial * e) := by
    rw [← Nat.mul_factorial_pred h]
    push_cast
    ring
  have h0 : ((f * e - 1).factorial * e : ℝ≥0∞) ≠ 0 := by
    simp [Nat.factorial_ne_zero, right_ne_zero_of_mul h]
  rw [hfac, ENNReal.mul_inv (.inr (by finiteness)) (.inr h0), mul_assoc,
    ENNReal.inv_mul_cancel h0 (by finiteness), mul_one]

/-- `(1 / (a ^ n n!)) · C(n, k)` splits into the normalizations `1 / (a ^ k k!)` and
`1 / (a ^ (n - k) (n - k)!)` in sizes `k` and `n - k`. -/
theorem inv_pow_mul_factorial_mul_choose (a : ℕ) {n k : ℕ} (hk : k ≤ n) :
    ((a : ℝ≥0∞) ^ n * n.factorial)⁻¹ * n.choose k =
      ((a : ℝ≥0∞) ^ k * k.factorial)⁻¹ * ((a : ℝ≥0∞) ^ (n - k) * (n - k).factorial)⁻¹ := by
  have hpow : a ^ n = a ^ k * a ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have hn : a ^ n * n.factorial =
      n.choose k * ((a ^ k * k.factorial) * (a ^ (n - k) * (n - k).factorial)) := by
    rw [hpow, ← Nat.choose_mul_factorial_mul_factorial hk]
    ring
  have hc := congrArg (Nat.cast : ℕ → ℝ≥0∞) hn
  push_cast at hc
  have h0 : (n.choose k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  have htop (j : ℕ) : (a : ℝ≥0∞) ^ j * j.factorial ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)
  rw [hc, ENNReal.mul_inv (.inl h0) (.inl (ENNReal.natCast_ne_top _)), mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul,
    ENNReal.mul_inv (.inr (htop _)) (.inl (htop _))]

end ENNReal
