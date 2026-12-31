/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The order of growth of `₀F₁`

For every complex `c` the regularized function `₀F₁(; c; w) = ∑ₖ wᵏ / (k! Γ(c + k))`
(`Complex.regularizedHGFun 0 {c}`) is an entire function of `w` of order at most `1/2`. Its
coefficients are at most `C σᵏ / (k!)²` in norm, for every `σ > 1`, and
`∑ₖ xᵏ / (k!)² ≤ exp (2 √x)` for `x ≥ 0`.

## Main results

* `Complex.exists_norm_regularizedHGFun_zero_singleton_le`: for every `σ > 1` there is a `C` with
  `‖₀F₁(; c; w)‖ ≤ C exp (2 √(σ ‖w‖))` for all `w`.
* `Complex.orderLE_regularizedHGFun_zero_singleton`: `₀F₁(; c; ·)` has order at most `1/2`.
-/

public section

open scoped Nat

namespace Complex

/-- For every complex `c` and every `σ > 1` there is a constant `C` such that
`‖₀F₁(; c; w)‖ ≤ C exp (2 √(σ ‖w‖))` for all complex `w`. -/
theorem exists_norm_regularizedHGFun_zero_singleton_le (c : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, ∀ w : ℂ, ‖regularizedHGFun 0 {c} w‖ ≤ C * Real.exp (2 * √(σ * ‖w‖)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_add_natCast_le c hσ
  refine ⟨C, fun w ↦ ?_⟩
  set x := √(σ * ‖w‖)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hxw : x ^ 2 = σ * ‖w‖ := Real.sq_sqrt (by positivity)
  have hexp : HasSum (fun k : ℕ ↦ x ^ k / k !) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hF := hasSum_regularizedHGFun (a := 0) (b := {c}) (by simp) w
  -- `(x ^ k / k!) ^ 2 ≤ (x ^ k / k!) * exp x`, so the sum of the squares is at most `exp x ^ 2`.
  refine (hF.norm_le_of_bounded (hexp.mul_left (C * Real.exp x)) fun k ↦ ?_).trans_eq ?_
  · calc ‖regularizedHGFunCoeff 0 {c} k * w ^ k‖
        = ‖(Gamma (c + k))⁻¹‖ * (‖w‖ ^ k / k !) := by
          rw [regularizedHGFunCoeff_zero_singleton, mul_inv, norm_mul, norm_mul, norm_inv,
            norm_natCast, norm_pow]
          ring
      _ ≤ C * σ ^ k / k ! * (‖w‖ ^ k / k !) := by gcongr; exact hC k
      _ = C * (x ^ k / k !) * (x ^ k / k !) := by
          rw [mul_assoc C, ← sq, div_pow, ← pow_mul, mul_comm k 2, pow_mul, hxw, mul_pow]
          ring
      _ ≤ C * Real.exp x * (x ^ k / k !) := by
          gcongr
          exact Real.pow_div_factorial_le_exp x hx k
  · rw [mul_assoc, ← Real.exp_add, two_mul]

/-- For every complex `c`, the entire function `₀F₁(; c; ·)` has order at most `1/2`. -/
theorem orderLE_regularizedHGFun_zero_singleton (c : ℂ) :
    TauCeti.OrderLE (regularizedHGFun 0 {c}) 2⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_regularizedHGFun_zero_singleton_le c one_lt_two
  rw [TauCeti.orderLE_def]
  intro A hA
  refine (Asymptotics.IsBigO.of_bound C (.of_forall fun w ↦ ?_)).trans
    (TauCeti.isBigO_exp_mul_norm_rpow (2 * √2) hA)
  rw [Real.norm_eq_abs, Real.abs_exp, ← one_div, ← Real.sqrt_eq_rpow, mul_assoc,
    ← Real.sqrt_mul zero_le_two]
  exact hC w

end Complex
