/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A first-order decrease of `log (1 + t ∑ p u) - ∑ q log (1 + t u)`

For nonnegative vectors `p`, `q` and weights `u ≥ 0` on a finite type, the function
`t ↦ log (1 + t * ∑ v, p v * u v) - ∑ v, q v * log (1 + t * u v)` vanishes at `t = 0` with
derivative `∑ v, (p v - q v) * u v`. When that derivative is negative, the function is negative at
some `t > 0`. The proof avoids derivatives: it uses `log (1 + x) ≤ x` on the first term and
`log (1 + x) ≥ x / (1 + x) ≥ x - x ^ 2` for `x ≥ 0` on the second.

When `p` and `q` are probability vectors and `q` vanishes wherever `p` does (so that the relative
entropy of `q` to `p` is finite), this is the change in that relative entropy when `p` is
reweighted by `1 + t * u` and renormalised, as for a restricted Boltzmann machine with an added
hidden unit.

## Main results

* `Real.exists_log_one_add_mul_sum_lt`: if `∑ v, (p v - q v) * u v < 0`, then
  `log (1 + t * ∑ v, p v * u v) < ∑ v, q v * log (1 + t * u v)` for some `t > 0`.
-/

public section

namespace Real

/-- A first-order decrease: if the weights `u ≥ 0` have a smaller mean under `p` than under the
nonnegative vector `q`, then `t ↦ log (1 + t ∑ v, p v * u v) - ∑ v, q v * log (1 + t * u v)`, which
vanishes at `0` with derivative `∑ v, (p v - q v) * u v`, is negative at some `t > 0`. -/
theorem exists_log_one_add_mul_sum_lt {V : Type*} [Fintype V] {p q u : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) (hu : ∀ v, 0 ≤ u v)
    (hA : ∑ v, (p v - q v) * u v < 0) :
    ∃ t : ℝ, 0 < t ∧ log (1 + t * ∑ v, p v * u v) < ∑ v, q v * log (1 + t * u v) := by
  set A := ∑ v, (p v - q v) * u v
  set B := ∑ v, q v * u v ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hq v) (sq_nonneg _)
  set t := -A / (2 * (B + 1)) with ht
  have htpos : 0 < t := div_pos (neg_pos.2 hA) (by positivity)
  have htB : t * (B + 1) = -A / 2 := by rw [ht]; field_simp
  refine ⟨t, htpos, ?_⟩
  -- `log (1 + x) ≤ x` on the left, and `log (1 + x) ≥ x / (1 + x) ≥ x - x ^ 2` on the right.
  have hpu : 0 ≤ ∑ v, p v * u v := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hp v) (hu v)
  have hleft : log (1 + t * ∑ v, p v * u v) ≤ t * ∑ v, p v * u v := by
    have hpos : 0 < 1 + t * ∑ v, p v * u v := by positivity
    have := log_le_sub_one_of_pos hpos
    linarith
  have hlog (v : V) : t * u v - (t * u v) ^ 2 ≤ log (1 + t * u v) := by
    have hx : 0 ≤ t * u v := mul_nonneg htpos.le (hu v)
    have hpos : 0 < 1 + t * u v := by positivity
    have h1 := one_sub_inv_le_log_of_pos hpos
    have h2 : t * u v - (t * u v) ^ 2 ≤ 1 - (1 + t * u v)⁻¹ := by
      rw [← sub_nonneg]
      have : 1 - (1 + t * u v)⁻¹ - (t * u v - (t * u v) ^ 2) = (t * u v) ^ 3 / (1 + t * u v) := by
        field_simp
        ring
      rw [this]
      positivity
    linarith
  have hright : t * ∑ v, q v * u v - t ^ 2 * B ≤ ∑ v, q v * log (1 + t * u v) := by
    have : t * ∑ v, q v * u v - t ^ 2 * B = ∑ v, q v * (t * u v - (t * u v) ^ 2) := by
      simp only [B, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [this]
    exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hlog v) (hq v)
  have hAeq : A = ∑ v, p v * u v - ∑ v, q v * u v := by
    simp only [A, ← Finset.sum_sub_distrib, sub_mul]
  nlinarith

end Real
