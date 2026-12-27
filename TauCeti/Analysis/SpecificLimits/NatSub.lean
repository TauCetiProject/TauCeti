/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# The complement of a proportion of the first `n` integers

Let `k : ℕ → ℕ` satisfy `k n / n → a`. If `a ≤ 1`, the truncated differences satisfy
`(n - k n) / n → 1 - a`. If `a < 1`, then moreover `k n < n` for large `n`, and `n - k n → ∞`; for
`a = 1` these two statements can fail, as `k n = n` shows. For the integer quotient `k n = n / 2`,
the larger half `n - n / 2` of `n` satisfies `(n - n / 2) / n → 1 / 2`.

## Main results

* `Filter.Tendsto.eventually_lt_of_natCast_div`: `k n < n` for large `n`, if `a < 1`.
* `Filter.Tendsto.natCast_sub_div`: `(n - k n) / n → 1 - a`, if `a ≤ 1`.
* `Filter.Tendsto.sub_atTop_of_natCast_div`: `n - k n → ∞`, if `a < 1`.
* `TauCeti.tendsto_natCast_sub_half_div_atTop`: `(n - n / 2) / n → 1 / 2`.
-/

public section

open Filter Topology

namespace Filter.Tendsto

variable {k : ℕ → ℕ} {a : ℝ}

/-- If `k n / n → a` with `a < 1`, then `k n < n` for large `n`. -/
theorem eventually_lt_of_natCast_div (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 a))
    (ha : a < 1) : ∀ᶠ n in atTop, k n < n := by
  filter_upwards [hk.eventually_lt_const ha, eventually_gt_atTop 0] with n hn hn0
  rwa [div_lt_one (Nat.cast_pos.2 hn0), Nat.cast_lt] at hn

/-- If `k n / n → a` with `a ≤ 1`, then `(n - k n) / n → 1 - a`, where `n - k n` is the truncated
difference of natural numbers. For `a > 1` the limit is `0`. -/
theorem natCast_sub_div (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 a)) (ha : a ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 (1 - a)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hk).max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_eq_left (sub_nonneg.2 ha)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← div_self hn', ← sub_div, ← zero_div (n : ℝ), max_div_div_right n.cast_nonneg]
  rcases le_total (k n) n with hkn | hkn
  · rw [Nat.cast_sub hkn, max_eq_left (sub_nonneg.2 (Nat.cast_le.2 hkn))]
  · rw [Nat.sub_eq_zero_of_le hkn, Nat.cast_zero, max_eq_right (sub_nonpos.2 (Nat.cast_le.2 hkn))]

/-- If `k n / n → a` with `a < 1`, then `n - k n → ∞`. -/
theorem sub_atTop_of_natCast_div (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 a))
    (ha : a < 1) : Tendsto (fun n ↦ n - k n) atTop atTop := by
  refine tendsto_natCast_atTop_iff.1 (((hk.natCast_sub_div ha.le).pos_mul_atTop (sub_pos.2 ha)
    tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)

end Filter.Tendsto

/-- The larger half `n - n / 2` of `n`, where `n / 2` is the integer quotient, satisfies
`(n - n / 2) / n → 1 / 2`. -/
theorem TauCeti.tendsto_natCast_sub_half_div_atTop :
    Tendsto (fun n : ℕ ↦ ((n - n / 2 : ℕ) : ℝ) / n) atTop (𝓝 2⁻¹) := by
  convert (tendsto_natCast_natDiv_div_atTop (R := ℝ) 2).natCast_sub_div (by norm_num) using 2
  norm_num
