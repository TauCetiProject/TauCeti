/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Ordinary.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sturm–Liouville form of Gauss's hypergeometric equation

Rewrites Gauss's hypergeometric differential equation on `(-1, 1)` into self-adjoint
Sturm–Liouville form
`(x ^ c * (1 - x) ^ (a + b - c + 1) * y')' = a * b * x ^ (c - 1) * (1 - x) ^ (a + b - c) * y`
for `y = ₂F₁(a, b; c; ·)`.

## Main statements

* `TauCeti.hasDerivAt_rpow_mul_one_sub_rpow_deriv_ordinaryHypergeometric`: Sturm–Liouville form
  for general `c ∉ −ℕ` on `(-1, 1)` (away from `0` unless `1 ≤ c`).
* `TauCeti.hasDerivAt_mul_one_sub_rpow_deriv_ordinaryHypergeometric`: specialization to `c = 1`
  on `(-1, 1)`.

## References

* NIST Digital Library of Mathematical Functions, equation 15.10.1.
-/

public section

namespace TauCeti

/-- **Sturm–Liouville form of Gauss's hypergeometric equation**: whenever `c` is not a nonpositive
integer, on `(-1, 1)` (away from `0` unless `1 ≤ c`, in particular on `(0, 1)`),
`y = ₂F₁(a, b; c; ·)` satisfies
`(x ^ c * (1 - x) ^ (a + b - c + 1) * y')' = a * b * x ^ (c - 1) * (1 - x) ^ (a + b - c) * y`. -/
theorem hasDerivAt_rpow_mul_one_sub_rpow_deriv_ordinaryHypergeometric (a b c : ℝ)
    (hc : ∀ k : ℕ, (k : ℝ) ≠ -c) {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0 ∨ 1 ≤ c) :
    HasDerivAt (fun y ↦ y ^ c * (1 - y) ^ (a + b - c + 1) * deriv (₂F₁ a b c) y)
      (a * b * x ^ (c - 1) * (1 - x) ^ (a + b - c) * ₂F₁ a b c x) x := by
  have hx_e : x ∈ Metric.eball (0 : ℝ) 1 := by
    rwa [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff, Real.norm_eq_abs]
  have hf := hasFPowerSeriesOnBall_ordinaryHypergeometric ℝ a b c
  have hd2 := (hf.deriv_ofScalars.analyticAt_of_mem hx_e).differentiableAt.hasDerivAt
  have h1x : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hd1 := (Real.hasDerivAt_rpow_const hx0).mul
    ((Real.hasDerivAt_rpow_const (p := a + b - c + 1) (Or.inl h1x.ne')).comp x
      ((hasDerivAt_id x).const_sub 1))
  refine (hd1.mul hd2).congr_deriv ?_
  have hode := ordinaryHypergeometric_gaussEquation_of_norm_lt_one (𝕂 := ℝ) a b c
    hc (Real.norm_eq_abs x ▸ hx)
  have hpow1 : (1 - x) ^ (a + b - c + 1) = (1 - x) ^ (a + b - c) * (1 - x) := by
    simpa only [sub_add_cancel] using Real.rpow_add_one h1x.ne' (a + b - c)
  have hpow0 : x ^ c = x ^ (c - 1) * x := by
    by_cases hx_ne : x = 0
    · subst hx_ne
      have hc0 : c ≠ 0 := fun h ↦ hc 0 (by simp [h])
      simp [hc0]
    · simpa only [sub_add_cancel] using Real.rpow_add_one hx_ne (c - 1)
  simp only [Pi.mul_apply, Function.comp_apply, add_sub_cancel_right, hpow0, hpow1]
  linear_combination x ^ (c - 1) * (1 - x) ^ (a + b - c) * hode

/-- **Sturm–Liouville form of Gauss's hypergeometric equation for `c = 1`**: on `(-1, 1)`,
`y = ₂F₁(a, b; 1; ·)` satisfies
`(x (1 - x) ^ (a + b) y')' = a b (1 - x) ^ (a + b - 1) y`. -/
theorem hasDerivAt_mul_one_sub_rpow_deriv_ordinaryHypergeometric (a b : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (fun y ↦ y * (1 - y) ^ (a + b) * deriv (₂F₁ a b 1) y)
      (a * b * (1 - x) ^ (a + b - 1) * ₂F₁ a b 1 x) x := by
  have h := hasDerivAt_rpow_mul_one_sub_rpow_deriv_ordinaryHypergeometric a b 1
    (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) hx (Or.inr le_rfl)
  simpa only [Real.rpow_one, sub_add_cancel, sub_self, Real.rpow_zero, mul_one] using h

end TauCeti
