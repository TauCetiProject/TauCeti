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

/-- Modulus of an exponential with complex coefficient on a horizontal line. -/
theorem norm_exp_mul_ofReal_add_ofReal_mul_I (s : ℂ) (u y : ℝ) :
    ‖exp (s * (↑u + y * I))‖ = Real.exp (s.re * u - s.im * y) := by
  simp [norm_exp, mul_re]

end Complex
