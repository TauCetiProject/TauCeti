/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The weighted integral `x^μ ∫ₓ¹ f(t) t^(-1-μ) dt`

For `μ > 0` the operator `f ↦ (x ↦ x^μ ∫ₓ¹ f(t) t^(-1-μ) dt)` on `(0, 1]` maps the power `t^p`,
`p ≠ μ`, to a combination of `x^μ` and `x^p`, and it is bounded on bounded functions with norm at
most `1/μ`. These are the two facts behind Golitschek's estimate for approximation by powers.

## Main statements

* `TauCeti.rpow_mul_integral_rpow_mul_rpow`: `x^μ ∫ₓ¹ t^p t^(-1-μ) dt = (x^μ - x^p)/(p - μ)`.
* `TauCeti.abs_rpow_mul_integral_le`: `|x^μ ∫ₓ¹ Q(t) t^(-1-μ) dt| ≤ M/μ` when `|Q| ≤ M` on
  `[x, 1]` for `0 < x ≤ 1` and `μ > 0`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 11, §5, p. 345.
-/

public section

open Set

namespace TauCeti

/-- For `x > 0` and `p ≠ μ`, `x^μ ∫ₓ¹ t^p t^(-1-μ) dt = (x^μ - x^p)/(p - μ)`. -/
theorem rpow_mul_integral_rpow_mul_rpow {x p μ : ℝ} (hx : 0 < x) (hpμ : p ≠ μ) :
    x ^ μ * ∫ t in x..1, t ^ p * t ^ (-1 - μ) = (x ^ μ - x ^ p) / (p - μ) := by
  have h0 : (0 : ℝ) ∉ uIcc x 1 := notMem_uIcc_of_lt hx one_pos
  have hcongr : ∫ t in x..1, t ^ p * t ^ (-1 - μ) = ∫ t in x..1, t ^ (p - μ - 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have ht0 : 0 < t := (lt_min hx one_pos).trans_le ht.1
      simp only [← Real.rpow_add ht0]
      ring_nf
  have hp : p - μ ≠ 0 := sub_ne_zero.2 hpμ
  rw [hcongr, integral_rpow (Or.inr ⟨fun h ↦ hp (by linarith), h0⟩), sub_add_cancel,
    Real.one_rpow, ← mul_div_assoc, mul_sub, mul_one, ← Real.rpow_add hx, add_sub_cancel]

/-- If `|Q| ≤ M` on `[x, 1]`, then `|x^μ ∫ₓ¹ Q(t) t^(-1-μ) dt| ≤ M/μ` for `0 < x ≤ 1` and
`μ > 0`. -/
theorem abs_rpow_mul_integral_le {Q : ℝ → ℝ} {M μ x : ℝ}
    (hQ : ∀ t ∈ Icc x 1, |Q t| ≤ M) (hμ : 0 < μ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    |x ^ μ * ∫ t in x..1, Q t * t ^ (-1 - μ)| ≤ M / μ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hQ 1 (right_mem_Icc.2 hx.2))
  have h0 : (0 : ℝ) ∉ uIcc x 1 := notMem_uIcc_of_lt hx.1 one_pos
  have hbound : |∫ t in x..1, Q t * t ^ (-1 - μ)| ≤ ∫ t in x..1, M * t ^ (-1 - μ) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx.2 (.of_forall fun t ht ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul M)
    have ht0 : 0 < t := hx.1.trans ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    gcongr
    exact hQ t ⟨ht.1.le, ht.2⟩
  have hint : x ^ μ * ∫ t in x..1, M * t ^ (-1 - μ) = M * ((1 - x ^ μ) / μ) := by
    have h := rpow_mul_integral_rpow_mul_rpow (p := 0) hx.1 hμ.ne
    simp only [Real.rpow_zero, one_mul, zero_sub, div_neg, ← neg_div, neg_sub] at h
    rw [intervalIntegral.integral_const_mul, mul_left_comm, h]
  have hxμ : 0 < x ^ μ := Real.rpow_pos_of_pos hx.1 μ
  rw [abs_mul, abs_of_pos hxμ]
  calc x ^ μ * |∫ t in x..1, Q t * t ^ (-1 - μ)|
      ≤ x ^ μ * ∫ t in x..1, M * t ^ (-1 - μ) := by gcongr
    _ = M * ((1 - x ^ μ) / μ) := hint
    _ ≤ M / μ := by
        rw [← mul_div_assoc]
        gcongr
        exact mul_le_of_le_one_right hM (by linarith)

end TauCeti
