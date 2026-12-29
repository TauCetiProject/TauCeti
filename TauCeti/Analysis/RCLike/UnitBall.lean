/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# The unit ball of `ℝ` or `ℂ`

For a scalar `γ` of norm less than one in `ℝ` or `ℂ`, the factor `1 - conj γ * γ = 1 - ‖γ‖²`,
which appears in Möbius maps of the unit disc and in the Schur algorithm, is nonzero. The
complex counterpart for two points, `1 - conj w * z ≠ 0`, is
`TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one`.

## Main results

* `RCLike.norm_pow_sub_pow_lt`: strict distance bound for powers on the closed unit ball.
* `RCLike.one_sub_conj_mul_self_ne_zero_of_norm_lt_one`: `1 - conj γ * γ ≠ 0` for `‖γ‖ < 1`.
-/

public section

namespace RCLike

variable {K : Type*} [RCLike K]

/-- For `‖γ‖ < 1`, the factor `1 - conj γ * γ = 1 - ‖γ‖²` is nonzero. -/
theorem one_sub_conj_mul_self_ne_zero_of_norm_lt_one {γ : K} (hγ : ‖γ‖ < 1) :
    1 - starRingEnd K γ * γ ≠ 0 := by
  rw [RCLike.conj_mul]
  exact_mod_cast (sub_pos.mpr (pow_lt_one₀ (norm_nonneg γ) hγ two_ne_zero)).ne'

/-- On the closed unit disc, the power map of degree at least two expands the
distance between distinct points by strictly less than its degree. -/
theorem norm_pow_sub_pow_lt {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hne : x ≠ y) {m : ℕ} (hm : 2 ≤ m) :
    ‖x ^ m - y ^ m‖ < m * ‖x - y‖ := by
  have hs : ‖x ^ 2 - y ^ 2‖ < 2 * ‖x - y‖ := by
    have hp := norm_sub_pos_iff.mpr hne
    have h : ‖x + y‖ < 2 := by
      nlinarith [parallelogram_law_with_norm K x y, norm_nonneg x, norm_nonneg y]
    rw [sq_sub_sq, norm_mul]
    exact mul_lt_mul_of_pos_right h hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hk : ‖x ^ k - y ^ k‖ ≤ k * ‖x - y‖ := by
    simpa only [one_pow, mul_one] using TauCeti.norm_pow_sub_pow_le hx hy k
  rw [pow_add, pow_add, Nat.cast_add, Nat.cast_ofNat, add_mul]
  apply lt_of_le_of_lt _ (add_lt_add_of_lt_of_le hs hk)
  apply TauCeti.norm_mul_sub_mul_le <;> rw [norm_pow]
  · exact pow_le_one₀ (norm_nonneg _) hy
  · exact pow_le_one₀ (norm_nonneg _) hx

end RCLike
