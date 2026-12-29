/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A regularized reciprocal

The functions `x ↦ x / (x² + ε)` converge pointwise to the totalized reciprocal as positive `ε`
tends to zero. Unlike the reciprocal, each regularizing function is continuous everywhere.
This limit is useful for regularizing inverses through functional calculus, including at zero.
The products `x * (x / (x² + ε))` are bounded by `1` and tend to `1` for `x ≠ 0`
(`Real.abs_mul_div_sq_add_le_one`, `Real.tendsto_mul_div_sq_add_nhdsGT_zero`), so they are
multipliers that approximate the constant `1` off the zeros of `x`.

The functions `a ↦ a / (a + e)²` regularize the reciprocal of a nonnegative `a` in the same way:
for `a, e ≥ 0` they are bounded by `a⁻¹`, and they tend to `a⁻¹` as `e → 0`, also at `a = 0`
(`Real.div_add_sq_le_inv`, `Real.tendsto_div_add_sq_nhds_zero`). With `a = ‖x‖²` they are the
squared norms of the regularized shrinkage fields `(‖x‖² + e)⁻¹ x` of the James–Stein estimator.
-/

public section

open Filter Topology

namespace Real

/-- As positive `ε` tends to zero, `x / (x² + ε)` tends to `x⁻¹`, also when `x = 0`. -/
theorem tendsto_div_sq_add_nhdsGT_zero (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ x / (x ^ 2 + ε)) (𝓝[>] 0) (𝓝 x⁻¹) := by
  by_cases hx : x = 0
  · simp [hx]
  · have he : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      continuousWithinAt_id.tendsto
    convert (tendsto_const_nhds (x := x)).div
      ((tendsto_const_nhds (x := x ^ 2)).add he)
      (by simpa using pow_ne_zero 2 hx) using 1
    simp [div_eq_mul_inv, pow_two, hx]

/-- For `ε ≥ 0`, the product of `x` with its regularized reciprocal `x / (x² + ε)` is bounded by
`1`. -/
theorem abs_mul_div_sq_add_le_one (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |x * (x / (x ^ 2 + ε))| ≤ 1 := by
  rw [← mul_div_assoc, ← sq, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right hε) (by positivity)

/-- As positive `ε` tends to zero, the product of `x ≠ 0` with its regularized reciprocal
`x / (x² + ε)` tends to `1`. -/
theorem tendsto_mul_div_sq_add_nhdsGT_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ x * (x / (x ^ 2 + ε))) (𝓝[>] 0) (𝓝 1) := by
  simpa [hx] using (tendsto_div_sq_add_nhdsGT_zero x).const_mul x

/-- For `a, e ≥ 0`, the regularized reciprocal `a / (a + e)²` is at most `a⁻¹`; at `a = 0` both
sides are `0`. -/
theorem div_add_sq_le_inv {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) : a / (a + e) ^ 2 ≤ a⁻¹ := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ha]
  nlinarith

/-- As `e` tends to zero, `a / (a + e)²` tends to `a⁻¹`, also when `a = 0`. -/
theorem tendsto_div_add_sq_nhds_zero (a : ℝ) :
    Tendsto (fun e : ℝ ↦ a / (a + e) ^ 2) (𝓝 0) (𝓝 a⁻¹) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h : Tendsto (fun e : ℝ ↦ (a + e) ^ 2) (𝓝 0) (𝓝 ((a + 0) ^ 2)) :=
    (tendsto_const_nhds.add tendsto_id).pow 2
  convert tendsto_const_nhds.div h (by simpa using ha) using 2
  rw [add_zero, sq, div_mul_cancel_left₀ ha]

end Real
