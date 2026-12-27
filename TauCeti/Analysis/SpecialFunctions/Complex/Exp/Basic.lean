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

For a root of unity `ζ` of order dividing `n ≠ 0`, the point `ζ exp (-ε / n)` lies in the open unit
disc for every `ε > 0`. This is the base of a q-series that tends radially to `ζ`.
-/

public section

namespace Complex

/-- The exponential at `-z` cancels the exponential at `z`. -/
theorem exp_neg_mul_exp (z : ℂ) : exp (-z) * exp z = 1 := by
  rw [exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]

/-- The complex exponential of the real logarithm of `x > 0` is `x`. -/
theorem exp_ofReal_log {x : ℝ} (hx : 0 < x) : exp (Real.log x : ℂ) = x := by
  rw [← ofReal_exp, Real.exp_log hx]

/-- If `∑ⱼ fⱼ = a` and `∑ⱼ gⱼ = b` with `Re fⱼ ≤ Re gⱼ` for every `j ≠ i`, then
`‖exp a‖ ≤ ‖exp b‖ exp (Re fᵢ - Re gᵢ)`. -/
theorem norm_exp_le_norm_exp_mul_exp_of_hasSum {ι : Type*} {f g : ι → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) (i : ι) (h : ∀ j ≠ i, (f j).re ≤ (g j).re) :
    ‖exp a‖ ≤ ‖exp b‖ * Real.exp ((f i).re - (g i).re) := by
  have hle := le_hasSum ((hasSum_re hg).sub (hasSum_re hf)) i fun j hj ↦ sub_nonneg.2 (h j hj)
  rw [norm_exp, norm_exp, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- If `ζ ^ n = 1` with `n ≠ 0`, then `ζ exp (-ε / n)` lies in the open unit disc for every
`ε > 0`. -/
theorem norm_mul_exp_neg_div_lt_one {n : ℕ} {ζ : ℂ} {ε : ℝ} (hζ : ζ ^ n = 1) (hn : n ≠ 0)
    (hε : 0 < ε) : ‖ζ * (Real.exp (-(ε / n)) : ℂ)‖ < 1 := by
  have : 0 < ε / n := div_pos hε (by positivity)
  rw [norm_mul, norm_eq_one_of_pow_eq_one hζ hn, one_mul, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.2 (by linarith)

end Complex
