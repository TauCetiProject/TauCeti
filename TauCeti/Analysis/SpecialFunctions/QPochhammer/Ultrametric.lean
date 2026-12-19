/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Norms of finite q-Pochhammer products in ultrametric fields

In an ultrametric normed field every factor `1 - x q ^ i` of a finite q-Pochhammer product
`(x; q)ₙ = ∏ i < n, (1 - x q ^ i)` with `‖x‖ < 1` and `‖q‖ ≤ 1` has norm one, so the product is a
unit of norm one (`TauCeti.norm_qPochhammer_of_norm_lt_one`). If `‖x‖ ≤ 1` and `‖q‖ < 1`, the
product is congruent to `1 - x` modulo terms of norm less than `‖x‖`, so for `n ≥ 1` it lies at
distance exactly `‖x‖` from one (`TauCeti.norm_qPochhammer_sub_one`). For `x = q = ϖ` these are
the denominators `(ϖ; ϖ)ₙ = ∏ j < n, (1 - ϖ ^ (j + 1))` of the q-Pochhammer series, whose norms
and distance from one control the coefficients of that series.
-/

public section

namespace TauCeti

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- In an ultrametric normed field, if `‖x‖ < 1` and `‖q‖ ≤ 1`, every finite q-Pochhammer product
`(x; q)ₙ = ∏ i < n, (1 - x q ^ i)` has norm one. -/
theorem norm_qPochhammer_of_norm_lt_one {x q : K} (hx : ‖x‖ < 1) (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖qPochhammer x q n‖ = 1 := by
  rw [qPochhammer_def, norm_prod]
  refine Finset.prod_eq_one fun i _ ↦ norm_one_sub_of_norm_lt_one ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq)).trans_lt hx

/-- In an ultrametric normed field, if `‖x‖ ≤ 1` and `‖q‖ < 1`, then for `n ≥ 1` the finite
q-Pochhammer product `(x; q)ₙ = ∏ i < n, (1 - x q ^ i)` is at distance exactly `‖x‖` from one. -/
theorem norm_qPochhammer_sub_one {x q : K} (hx : ‖x‖ ≤ 1) (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖qPochhammer x q n - 1‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp [qPochhammer_zero_left]
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn₀
    · simp [qPochhammer_one]
    -- `(x; q)ₙ₊₁ - 1 = ((x; q)ₙ - 1) (1 - x q ^ n) - x q ^ n`, and the first term has norm `‖x‖`,
    -- strictly larger than the norm `‖x‖ ‖q‖ ^ n` of the second.
    have hsplit : qPochhammer x q (n + 1) - 1 =
        (qPochhammer x q n - 1) * (1 - x * q ^ n) - x * q ^ n := by
      rw [qPochhammer_succ]
      ring
    have hlt : ‖x * q ^ n‖ < ‖x‖ := by
      rw [norm_mul, norm_pow]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 hx₀) (pow_lt_one₀ (norm_nonneg q) hq hn₀)
    have hfac : ‖(qPochhammer x q n - 1) * (1 - x * q ^ n)‖ = ‖x‖ := by
      rw [norm_mul, ih hn₀, norm_one_sub_of_norm_lt_one (hlt.trans_le hx), mul_one]
    rw [hsplit, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hfac]; exact hlt.ne'), hfac, norm_neg, max_eq_left hlt.le]

end TauCeti
