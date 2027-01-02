/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Basic facts on complex exponentials

Exponential factors at opposite arguments cancel, as in the scaling of Weber functions.
The complex exponential inverts the real logarithm on positive reals: `exp (log x) = x` in `ℂ`
for `x > 0`.

The modulus of the exponential of a sum `∑ⱼ fⱼ` is compared with that of the exponential of a
second sum `∑ⱼ gⱼ` when the real parts of the terms are ordered except at one index, as in the
minor-arc bounds for partition generating functions.

The modulus of `exp z` is at least `exp (-‖z‖)`, the counterpart of Mathlib's upper bound
`Complex.norm_exp_le_exp_norm`. The preimage of a disc about `0` under `exp` is a half-plane.

For `‖ζ‖ ≤ 1` and `x > 0` the point `ζ exp (-x)` lies in the open unit disc. If `ζ` is a root of
unity, this is the base of a q-series that tends radially to `ζ` as `x → 0⁺`. If `ζ ^ m = 1`, the
`m`-th power of `ζ exp (-x / m)` is `exp (-x)`.
-/

public section

namespace Complex

/-- The exponential at `-z` cancels the exponential at `z`. -/
theorem exp_neg_mul_exp (z : ℂ) : exp (-z) * exp z = 1 := by
  rw [exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]

/-- The complex exponential of the real logarithm of `x > 0` is `x`. -/
theorem exp_ofReal_log {x : ℝ} (hx : 0 < x) : exp (Real.log x : ℂ) = x := by
  rw [← ofReal_exp, Real.exp_log hx]

/-- The modulus of `exp z` is at least `exp (-‖z‖)`. See `Complex.norm_exp_le_exp_norm` for the
upper bound. -/
theorem exp_neg_norm_le_norm_exp (z : ℂ) : Real.exp (-‖z‖) ≤ ‖exp z‖ := by
  rw [norm_exp]
  exact Real.exp_le_exp.2 (neg_le_of_abs_le (abs_re_le_norm z))

/-- The preimage of the disc of radius `r > 0` about `0` under the exponential function is the
half-plane `Re z < log r`. -/
theorem exp_preimage_ball_zero {r : ℝ} (hr : 0 < r) :
    exp ⁻¹' Metric.ball 0 r = {z | z.re < Real.log r} := by
  ext z
  simp [norm_exp, Real.lt_log_iff_exp_lt hr]

/-- If `∑ⱼ fⱼ = a` and `∑ⱼ gⱼ = b` with `Re fⱼ ≤ Re gⱼ` for every `j ≠ i`, then
`‖exp a‖ ≤ ‖exp b‖ exp (Re fᵢ - Re gᵢ)`. -/
theorem norm_exp_le_norm_exp_mul_exp_of_hasSum {ι : Type*} {f g : ι → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) (i : ι) (h : ∀ j ≠ i, (f j).re ≤ (g j).re) :
    ‖exp a‖ ≤ ‖exp b‖ * Real.exp ((f i).re - (g i).re) := by
  have hle := le_hasSum ((hasSum_re hg).sub (hasSum_re hf)) i fun j hj ↦ sub_nonneg.2 (h j hj)
  rw [norm_exp, norm_exp, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- If `‖ζ‖ ≤ 1`, then `ζ exp (-x)` lies in the open unit disc for every `x > 0`. -/
theorem norm_mul_exp_neg_lt_one {ζ : ℂ} {x : ℝ} (hζ : ‖ζ‖ ≤ 1) (hx : 0 < x) :
    ‖ζ * (Real.exp (-x) : ℂ)‖ < 1 := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hζ).trans_lt
    (Real.exp_lt_one_iff.2 (neg_neg_of_pos hx))

/-- If `ζ ^ m = 1` and `m ≠ 0`, the `m`-th power of `ζ exp (-x / m)` is `exp (-x)`. -/
theorem mul_exp_neg_div_pow_of_pow_eq_one {ζ : ℂ} {m : ℕ} (hζ : ζ ^ m = 1) (hm : m ≠ 0) (x : ℝ) :
    (ζ * (Real.exp (-(x / m)) : ℂ)) ^ m = Real.exp (-x) := by
  rw [mul_pow, hζ, one_mul, ← ofReal_pow, ← Real.exp_natCast_mul, mul_neg,
    mul_div_cancel₀ x (Nat.cast_ne_zero.2 hm)]

end Complex
