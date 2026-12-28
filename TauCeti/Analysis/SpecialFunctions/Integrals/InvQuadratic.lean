/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals with a positive quadratic denominator

For positive `A` and `B`, write `d = √(A / B)`. The integral of
`(A + B * s²)⁻¹` from `a` to `b` is
`(B * d)⁻¹ * (arctan (b / d) - arctan (a / d))`.
For positive `A` and nonnegative `B`, if the reciprocal integral is `J`, the
integral of `B * s² / (A + B * s²)` on the same interval is `b - a - A * J`.
These formulas evaluate the reciprocal scale and scalar potential of a
shrinking Einstein flow.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open MeasureTheory

namespace TauCeti

/-- The reciprocal of a positive quadratic with no linear term has an arctangent integral. -/
theorem integral_inv_const_add_mul_sq {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ s in a..b, (A + B * s ^ 2)⁻¹) =
      (B * Real.sqrt (A / B))⁻¹ *
        (Real.arctan (b / Real.sqrt (A / B)) - Real.arctan (a / Real.sqrt (A / B))) := by
  set d := Real.sqrt (A / B) with hd_def
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos hA hB)
  have hsq : B * d ^ 2 = A := by
    rw [Real.sq_sqrt (div_nonneg hA.le hB.le)]
    field_simp
  have hfactor (s : ℝ) : (A + B * s ^ 2)⁻¹ = B⁻¹ * (d ^ 2 + s ^ 2)⁻¹ := by
    rw [← mul_inv, mul_add, hsq]
  calc
    (∫ s in a..b, (A + B * s ^ 2)⁻¹) =
        B⁻¹ * (∫ s in a..b, (d ^ 2 + s ^ 2)⁻¹) := by
      simp only [hfactor, intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [integral_inv_sq_add_sq hd.ne']
      simp only [mul_inv, mul_assoc, hd_def]

/-- The integral of `B * s² / (A + B * s²)` over `a..b` is `b - a - A * J`,
where `J` is the integral of the reciprocal quadratic over the same interval. -/
theorem integral_mul_sq_div_const_add_mul_sq {A B a b : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    (∫ s in a..b, B * s ^ 2 / (A + B * s ^ 2)) =
      (b - a) - A * ∫ s in a..b, (A + B * s ^ 2)⁻¹ := by
  have hpos (s : ℝ) : 0 < A + B * s ^ 2 :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg hB (sq_nonneg _))
  have hcont : Continuous (fun s : ℝ ↦ (A + B * s ^ 2)⁻¹) :=
    (by fun_prop : Continuous fun s : ℝ ↦ A + B * s ^ 2).inv₀ (fun s ↦ (hpos s).ne')
  have hinv : IntervalIntegrable (fun s : ℝ ↦ A * (A + B * s ^ 2)⁻¹) volume a b :=
    (hcont.const_mul A).intervalIntegrable a b
  have hsplit (s : ℝ) : B * s ^ 2 / (A + B * s ^ 2) =
      1 - A * (A + B * s ^ 2)⁻¹ := by
    field_simp [(hpos s).ne']
    ring
  simp only [hsplit, intervalIntegral.integral_sub intervalIntegrable_const hinv,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_one]

end TauCeti
