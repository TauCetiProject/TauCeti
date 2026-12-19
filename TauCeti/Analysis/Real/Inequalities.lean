/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real inequalities

## Main results

* `Real.le_add_sq_div_two_mul_of_sq_div_le`: if `m ≤ b + d² / (2σ)` and the penalty `δ₀² / (2τ)`
  beats `c' - m + δ₀² / (2σ)` with `0 < τ ≤ σ`, then `c' ≤ b + d² / (2τ)` for every `d ≥ δ₀ ≥ 0`.
* `Real.prod_range_pow_succ_sub_one_pos`: for `1 < q` and `r : ℕ`,
  `0 < ∏_{i < r} (q ^ (i + 1) - 1)`.
* `Real.sub_mul_pow_mul_pow_choose_le_mul_prod_pow_sub_one`: for `1 ≤ q` and `r : ℕ`,
  `(q - r) * q ^ r * q ^ r.choose 2 ≤ q * ∏_{i < r} (q ^ (i + 1) - 1)`.
* `Real.le_add_sqrt_sq_add_one_mul_of_sq_le`: for `a ≥ 0`, `x ^ 2 ≤ a ^ 2 + 2 h a x` implies
  `x ≤ (h + √(h ^ 2 + 1)) a`, the larger root of `x ^ 2 - 2 h a x - a ^ 2`.
-/

public section

namespace Real

/-- A quadratic penalty inequality: if `m ≤ b + d² / (2σ)` and the penalty
`δ₀² / (2τ)` already beats `c' - m + δ₀² / (2σ)` with `τ ≤ σ`, then every point at distance
`d ≥ δ₀` satisfies `c' ≤ b + d² / (2τ)`. -/
theorem le_add_sq_div_two_mul_of_sq_div_le {δ₀ d τ σ m b c' : ℝ} (hδ₀ : 0 ≤ δ₀) (hdδ : δ₀ ≤ d)
    (hτ₀ : 0 < τ) (hτσ : τ ≤ σ)
    (hτK : c' - m + δ₀ ^ 2 / (2 * σ) ≤ δ₀ ^ 2 / 2 * τ⁻¹) (h : m ≤ b + d ^ 2 / (2 * σ)) :
    c' ≤ b + d ^ 2 / (2 * τ) := by
  have hw : 0 ≤ 1 / (2 * τ) - 1 / (2 * σ) := by
    rw [sub_nonneg]
    gcongr
  have hsq : δ₀ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hδ₀ hdδ 2
  have key : δ₀ ^ 2 * (1 / (2 * τ) - 1 / (2 * σ)) ≤ d ^ 2 * (1 / (2 * τ) - 1 / (2 * σ)) :=
    mul_le_mul_of_nonneg_right hsq hw
  have e₁ : δ₀ ^ 2 / 2 * τ⁻¹ = δ₀ ^ 2 / (2 * τ) := by field_simp
  have e₂ : d ^ 2 * (1 / (2 * τ) - 1 / (2 * σ)) = d ^ 2 / (2 * τ) - d ^ 2 / (2 * σ) := by ring
  have e₃ : δ₀ ^ 2 * (1 / (2 * τ) - 1 / (2 * σ)) = δ₀ ^ 2 / (2 * τ) - δ₀ ^ 2 / (2 * σ) := by
    ring
  linarith

/-- For any real `q > 1` and `r : ℕ`, the product `∏_{i < r} (q ^ (i + 1) - 1)` is strictly
positive. -/
theorem prod_range_pow_succ_sub_one_pos {q : ℝ} (hq : 1 < q) (r : ℕ) :
    0 < ∏ i ∈ Finset.range r, (q ^ (i + 1) - 1) :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr (one_lt_pow₀ hq i.succ_ne_zero)

/-- Finite-product Bernoulli-type lower bound: for `1 ≤ q` and `r : ℕ`,
`(q - r) * q ^ r * q ^ r.choose 2 ≤ q * ∏_{i < r} (q ^ (i + 1) - 1)`. -/
theorem sub_mul_pow_mul_pow_choose_le_mul_prod_pow_sub_one {q : ℝ} (hq : 1 ≤ q) (r : ℕ) :
    (q - (r : ℝ)) * q ^ r * q ^ r.choose 2 ≤ q * ∏ i ∈ Finset.range r, (q ^ (i + 1) - 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hstep : (q - ((m : ℝ) + 1)) * q ^ (m + 1) ≤ (q - (m : ℝ)) * (q ^ (m + 1) - 1) := by
      linarith only [le_self_pow₀ hq m.add_one_ne_zero, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hfac : 0 ≤ q ^ (m + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ hq)
    rw [Nat.cast_succ, Finset.prod_range_succ, Nat.choose_succ_succ', Nat.choose_one_right]
    calc (q - ((m : ℝ) + 1)) * q ^ (m + 1) * q ^ (m + m.choose 2)
        = (q - ((m : ℝ) + 1)) * q ^ (m + 1) * (q ^ m.choose 2 * q ^ m) := by rw [pow_add]; ring
      _ ≤ (q - (m : ℝ)) * (q ^ (m + 1) - 1) * (q ^ m.choose 2 * q ^ m) := by gcongr
      _ = (q - (m : ℝ)) * q ^ m * q ^ m.choose 2 * (q ^ (m + 1) - 1) := by ring
      _ ≤ q * (∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1) := by gcongr
      _ = q * ((∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1)) := by ring

/-- **The larger root of a quadratic inequality.** If `a ≥ 0` and `x ^ 2 ≤ a ^ 2 + 2 h a x`, then
`x ≤ (h + √(h ^ 2 + 1)) a`: the quadratic `x ^ 2 - 2 h a x - a ^ 2` factors as
`(x - (h + √(h ^ 2 + 1)) a) (x - (h - √(h ^ 2 + 1)) a)`, and is positive to the right of its larger
root. -/
theorem le_add_sqrt_sq_add_one_mul_of_sq_le {x a h : ℝ} (ha : 0 ≤ a)
    (hx : x ^ 2 ≤ a ^ 2 + 2 * h * a * x) : x ≤ (h + √(h ^ 2 + 1)) * a := by
  have hr : √(h ^ 2 + 1) ^ 2 = h ^ 2 + 1 := sq_sqrt (by positivity)
  have hfactor : (x - (h + √(h ^ 2 + 1)) * a) * (x - (h - √(h ^ 2 + 1)) * a) =
      x ^ 2 - 2 * h * a * x - a ^ 2 := by
    linear_combination (-a ^ 2) * hr
  by_contra! hlt
  have hroot : (h - √(h ^ 2 + 1)) * a ≤ (h + √(h ^ 2 + 1)) * a := by
    linarith [mul_nonneg (sqrt_nonneg (h ^ 2 + 1)) ha]
  have hpos := mul_pos (sub_pos.2 hlt) (sub_pos.2 (hroot.trans_lt hlt))
  rw [hfactor] at hpos
  linarith

end Real
