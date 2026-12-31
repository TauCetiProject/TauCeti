/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Monoid.MulUnit

/-!
# Vanishing criteria from scaling the norm

Let `a` be an element of a normed ring such that left multiplication by `a` multiplies every norm by
at least `c`. This file gives two criteria for an element `d` to vanish, by the decay of `aⁿ d`:

* `TauCeti.NormedRing.eq_zero_of_norm_pow_mul_le`: `d = 0` if `aⁿ d` decays faster than `cⁿ`.
* `TauCeti.NormedRing.eq_zero_of_norm_pow_mul_le_sq`: `d = 0` if `0 < c < 1` and `aⁿ d` is of second
  order, that is, bounded by a multiple of `(cⁿ)²`.
-/

public section

namespace TauCeti.NormedRing

/-- Let `c * ‖x‖ ≤ ‖a * x‖` for all `x`. If `a ^ (M + j) * d` is bounded by a multiple of `δ ^ j`
for some `δ` with `|δ| < c`, then `d = 0`. -/
theorem eq_zero_of_norm_pow_mul_le {R : Type*} [NormedRing R] {a : R} {c δ C : ℝ} (hδ : |δ| < c)
    (ha : ∀ x : R, c * ‖x‖ ≤ ‖a * x‖) {d : R} {M : ℕ}
    (h : ∀ j, ‖a ^ (M + j) * d‖ ≤ C * δ ^ j) : d = 0 := by
  have hc : 0 < c := (abs_nonneg δ).trans_lt hδ
  have hle (j : ℕ) : c ^ M * ‖d‖ ≤ C * (δ / c) ^ j := by
    have hj := (pow_mul_norm_le_norm_pow_mul hc.le ha (M + j) d).trans (h j)
    rw [pow_add] at hj
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hc j)]
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := δ / c) (by
    rwa [abs_div, abs_of_pos hc, div_lt_one hc])).const_mul C
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.1 <|
    nonpos_of_mul_nonpos_right (ge_of_tendsto' hlim hle) (pow_pos hc M)

/-- **Second-order vanishing.** Let `c * ‖x‖ ≤ ‖a * x‖` for all `x`, with `0 < c < 1`. If
`a ^ (M + j) * d` is bounded by a multiple of `(c ^ j) ^ 2`, then `d = 0`. -/
theorem eq_zero_of_norm_pow_mul_le_sq {R : Type*} [NormedRing R] {a : R} {c C : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (ha : ∀ x : R, c * ‖x‖ ≤ ‖a * x‖) {d : R} {M : ℕ}
    (h : ∀ j, ‖a ^ (M + j) * d‖ ≤ C * (c ^ j) ^ 2) : d = 0 := by
  refine eq_zero_of_norm_pow_mul_le (δ := c ^ 2) ?_ ha fun j ↦
    (h j).trans_eq (by rw [pow_right_comm])
  rw [abs_of_pos (pow_pos hc.1 2)]
  exact pow_lt_self_of_lt_one₀ hc.1 hc.2 one_lt_two

end TauCeti.NormedRing
