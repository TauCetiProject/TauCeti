/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences
import TauCeti.Analysis.SpecialFunctions.Pow.Exp.Mul

/-!
# Inequalities for the upper incomplete Gamma function

For real `a` and `x > 0`, the function `N(a, x) = x^{1-a} e^x Γ(a, x)` compares `Γ(a, x)` with its
leading behaviour `x^{a-1} e^{-x}` at infinity. This file proves the bounds of DLMF 8.10.1 and
8.10.3–8.10.6 for it. The inequality 8.10.1 itself, `N(a, x) ≤ 1` for `a ≤ 1`, is
`Complex.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_le_one`.

`Γ(a, x)` is the real part of `Complex.upperIncompleteGamma a x`, which is real for real `a` and
`x > 0`, so that `a` may be zero or negative.

The lower Padé bounds in 8.10.5–8.10.6 follow from a comparison principle: `N` solves
`N' = (1 + (1 - a)/x) N - 1`, and a function `R` that is bounded near infinity and satisfies this
equation with `>` in place of `=` lies below `N`, because `Γ(a, x) - x^{a-1} e^{-x} R(x)` is
decreasing with limit `0` at infinity. The upper bounds follow from the lower bounds at `a - 1`, by
the recurrence `N(a, x) = 1 + ((a - 1)/x) N(a - 1, x)`, in which `a - 1` is negative.

## Main results

* `Complex.rpow_mul_exp_neg_le_upperIncompleteGamma_ofReal_re`: the reverse of 8.10.1, for `1 ≤ a`;
* `Complex.mem_Ioc_of_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq`: `0 < ϑ ≤ 1` for
  `a ≤ 2` and `a ≠ 1`, 8.10.4;
* `Complex.tendsto_atTop_nhds_one_of_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq`: `ϑ → 1` as
  `x → ∞` for `a ≠ 1`, 8.10.3;
* `Complex.lt_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re`: the comparison principle, a lower
  bound for `N(a, x)` from a differential inequality;
* `Complex.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo` and
  `Complex.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo_two`: the bounds 8.10.5–8.10.6
  for `n = 1` and `n = 2`, for `a < 1`.

The factor `ϑ` of 8.10.3 is defined by `N(a, x) = 1 + ((a - 1)/x) ϑ`. For `a ≠ 1` this determines
it, and the recurrence `Real.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq_one_add`
identifies it as `ϑ = N(a - 1, x)`. At `a = 1` the equation reads `N(1, x) = 1` and holds for every
`ϑ`, so the results about an arbitrary solution `ϑ` exclude `a = 1`.

## References

* [NIST Digital Library of Mathematical Functions, §8.10](https://dlmf.nist.gov/8.10)
-/

public section

open Filter Set
open scoped Topology

namespace Complex

variable {a x : ℝ}

/-! ### Elementary bounds and the correction factor `ϑ` -/

/-- **The reverse of DLMF 8.10.1**: for `1 ≤ a` and `0 < x`, `x^{a-1} e^{-x} ≤ Γ(a, x)`. -/
theorem rpow_mul_exp_neg_le_upperIncompleteGamma_ofReal_re (ha : 1 ≤ a) (hx : 0 < x) :
    x ^ (a - 1) * Real.exp (-x) ≤ (upperIncompleteGamma a x).re := by
  have h := Real.upperIncompleteGamma_ofReal_re_add_one (a - 1) hx
  rw [sub_add_cancel] at h
  rw [h]
  exact le_add_of_nonneg_left (mul_nonneg (by linarith)
    (upperIncompleteGamma_ofReal_re_pos (a - 1) hx).le)

/-- **DLMF 8.10.4**: for `a ≤ 2` and `0 < x`, the factor `ϑ` defined by DLMF 8.10.3,
`x^{1-a} e^x Γ(a, x) = 1 + ((a - 1)/x) ϑ`, satisfies `0 < ϑ ≤ 1`. At `a = 1` the equation does not
determine `ϑ`. -/
theorem mem_Ioc_of_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq {ϑ : ℝ} (ha : a ≤ 2)
    (ha1 : a ≠ 1) (hx : 0 < x)
    (hϑ : x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re = 1 + (a - 1) / x * ϑ) :
    ϑ ∈ Ioc 0 1 := by
  rw [Real.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq_one_add a hx] at hϑ
  rw [← mul_left_cancel₀ (div_ne_zero (sub_ne_zero.2 ha1) hx.ne') (add_left_cancel hϑ)]
  exact ⟨mul_pos (by positivity) (upperIncompleteGamma_ofReal_re_pos _ hx),
    rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_le_one (by linarith) hx⟩

/-! ### The Padé bounds -/

section Comparison

variable {R R' : ℝ → ℝ}

/-- The derivative of `Γ(a, y) - y^{a-1} e^{-y} R(y)`. -/
private theorem hasDerivAt_upperIncompleteGamma_sub (a : ℝ) {y : ℝ} (hy : 0 < y)
    (hR : HasDerivAt R (R' y) y) :
    HasDerivAt (fun y : ℝ => (upperIncompleteGamma a y).re - y ^ (a - 1) * Real.exp (-y) * R y)
      (-(y ^ (a - 1) * Real.exp (-y) * (1 + R' y - (1 + (1 - a) / y) * R y))) y := by
  refine ((Real.hasDerivAt_upperIncompleteGamma_ofReal_re a hy).fun_sub
    (((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hy.ne')).fun_mul
      (hasDerivAt_neg y).exp).fun_mul hR)).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne' (a - 1)]
  field_simp
  ring

/-- `Γ(a, y) - y^{a-1} e^{-y} R(y)` tends to `0` when `R` is bounded near infinity. -/
private theorem tendsto_upperIncompleteGamma_sub (a : ℝ)
    (hR : IsBoundedUnder (· ≤ ·) atTop fun y => |R y|) :
    Tendsto (fun y : ℝ => (upperIncompleteGamma a y).re - y ^ (a - 1) * Real.exp (-y) * R y)
      atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => y ^ (a - 1) * Real.exp (-y)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a - 1) 1 one_pos
  simpa using (Real.tendsto_upperIncompleteGamma_ofReal_re_atTop a).sub
    (h.zero_mul_isBoundedUnder_le (g := R) hR)

/-- **Comparison principle.** The function `N(y) = y^{1-a} e^y Γ(a, y)` solves
`N' = (1 + (1 - a)/y) N - 1`. If `R` is bounded near infinity and `R' > (1 + (1 - a)/y) R - 1` for
all `y > x`, then `R(x) < N(x)`. -/
theorem lt_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re (hx : 0 < x)
    (hR : ∀ y, x ≤ y → HasDerivAt R (R' y) y)
    (hRb : IsBoundedUnder (· ≤ ·) atTop fun y => |R y|)
    (h : ∀ y, x < y → (1 + (1 - a) / y) * R y - 1 < R' y) :
    R x < x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re := by
  refine (Real.lt_rpow_mul_exp_mul_iff hx).2 (sub_pos.1
    (TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_neg (x := x)
      (f := fun y : ℝ => (upperIncompleteGamma a y).re - y ^ (a - 1) * Real.exp (-y) * R y)
      (fun y hy => (hasDerivAt_upperIncompleteGamma_sub a (hx.trans_le hy)
        (hR y hy)).continuousAt.continuousWithinAt)
      (fun y hy => hasDerivAt_upperIncompleteGamma_sub a (hx.trans hy) (hR y hy.le))
      (tendsto_upperIncompleteGamma_sub a hRb) fun y hy => ?_))
  have hy0 := hx.trans hy
  have : 0 < 1 + R' y - (1 + (1 - a) / y) * R y := by linarith [h y hy]
  exact neg_lt_zero.2 (by positivity)

end Comparison

/-- A function with values in `[0, 1]` for `y > 0` is bounded near infinity. -/
private theorem isBoundedUnder_abs_of_mem_Icc {R : ℝ → ℝ} (hR : ∀ y, 0 < y → R y ∈ Icc 0 1) :
    IsBoundedUnder (· ≤ ·) atTop fun y => |R y| :=
  isBoundedUnder_of_eventually_le (a := 1) <| (eventually_gt_atTop 0).mono fun y hy => by
    rw [abs_of_nonneg (hR y hy).1]
    exact (hR y hy).2

/-- The left inequality in DLMF 8.10.5 for `n = 1`. -/
private theorem div_lt_rpow_mul_exp_mul_upperIncompleteGamma (ha : a < 1) (hx : 0 < x) :
    x / (x + 1 - a) < x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 1 - b := ⟨1 - a, by ring⟩
  have hb : 0 < b := by linarith
  refine lt_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re (R := fun y => y / (y + 1 - (1 - b)))
    (R' := fun y => b / (y + b) ^ 2) hx (fun y hy => ?_)
    (isBoundedUnder_abs_of_mem_Icc fun y hy => ?_) (fun y hy => ?_)
  · have _ := hx.trans_le hy
    refine ((hasDerivAt_id' y).fun_div (((hasDerivAt_id' y).add_const 1).sub_const (1 - b))
      (by linarith)).congr_deriv ?_
    rw [show y + 1 - (1 - b) = y + b by ring]
    ring
  · exact ⟨div_nonneg hy.le (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · have hy := hx.trans hy
    rw [show y + 1 - (1 - b) = y + b by ring]
    suffices h : (1 + (1 - (1 - b)) / y) * (y / (y + b)) - 1 = 0 by rw [h]; positivity
    field_simp
    ring

/-- The left inequality in DLMF 8.10.5 for `n = 2`. -/
private theorem lt_rpow_mul_exp_mul_upperIncompleteGamma_two (ha : a < 1) (hx : 0 < x) :
    x * (x + 3 - a) / (x ^ 2 + 2 * (2 - a) * x + (1 - a) * (2 - a)) <
      x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 1 - b := ⟨1 - a, by ring⟩
  have hb : 0 < b := by linarith
  set D : ℝ → ℝ := fun y => y ^ 2 + 2 * (2 - (1 - b)) * y + (1 - (1 - b)) * (2 - (1 - b))
    with hD
  have hDpos {y : ℝ} (hy : 0 < y) : 0 < D y := by
    rw [show D y = y ^ 2 + 2 * (1 + b) * y + b * (1 + b) by rw [hD]; ring]
    positivity
  have hD' (y : ℝ) : HasDerivAt D (2 * y + 2 * (1 + b)) y :=
    (((hasDerivAt_pow 2 y).add ((hasDerivAt_id' y).const_mul _)).add_const _).congr_deriv
      (by push_cast; ring)
  have hN' (y : ℝ) : HasDerivAt (fun y => y * (y + 3 - (1 - b))) (2 * y + 2 + b) y :=
    ((hasDerivAt_id' y).fun_mul (((hasDerivAt_id' y).add_const 3).sub_const _)).congr_deriv
      (by ring)
  refine lt_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re
    (R := fun y => y * (y + 3 - (1 - b)) / D y) hx
    (fun y hy => (hN' y).fun_div (hD' y) (hDpos (hx.trans_le hy)).ne')
    (isBoundedUnder_abs_of_mem_Icc fun y hy => ⟨?_, ?_⟩) (fun y hy => ?_)
  · exact div_nonneg (mul_nonneg hy.le (by linarith)) (hDpos hy).le
  · refine div_le_one_of_le₀ ?_ (hDpos hy).le
    have := mul_pos hb hy
    have := mul_pos hb hb
    simp only [hD]
    nlinarith
  · have hy := hx.trans hy
    have h0 := hDpos hy
    rw [← sub_pos]
    suffices h : ((2 * y + 2 + b) * D y - y * (y + 3 - (1 - b)) * (2 * y + 2 * (1 + b))) /
        D y ^ 2 - ((1 + (1 - (1 - b)) / y) * (y * (y + 3 - (1 - b)) / D y) - 1) =
        2 * b * (b + 1) / D y ^ 2 by rw [h]; positivity
    field_simp
    simp only [hD]
    ring

/-- An upper bound for `N(a, x) = x^{1-a} e^x Γ(a, x)` with `a < 1`, from a lower bound for
`N(a - 1, x)`, by the recurrence `N(a, x) = 1 + ((a - 1)/x) N(a - 1, x)`. -/
private theorem rpow_mul_exp_mul_upperIncompleteGamma_lt {r : ℝ} (ha : a < 1) (hx : 0 < x)
    (h : r < x ^ (1 - (a - 1)) * Real.exp x * (upperIncompleteGamma (a - 1 : ℝ) x).re) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re < 1 + (a - 1) / x * r := by
  rw [Real.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq_one_add a hx]
  gcongr 1 + ?_
  exact mul_lt_mul_of_neg_left h (div_neg_of_neg_of_pos (sub_neg.2 ha) hx)

/-- **DLMF 8.10.5–8.10.6 for `n = 1`**: for `a < 1` and `0 < x`,
`x/(x + 1 - a) < x^{1-a} e^x Γ(a, x) < (x + 1)/(x + 2 - a)`. -/
theorem rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo (ha : a < 1) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re ∈
      Ioo (x / (x + 1 - a)) ((x + 1) / (x + 2 - a)) := by
  refine ⟨div_lt_rpow_mul_exp_mul_upperIncompleteGamma ha hx,
    (rpow_mul_exp_mul_upperIncompleteGamma_lt ha hx
      (div_lt_rpow_mul_exp_mul_upperIncompleteGamma (by linarith) hx)).trans_eq ?_⟩
  have h1 : x + 1 - (a - 1) ≠ 0 := by linarith
  have h2 : x + 2 - a ≠ 0 := by linarith
  field_simp
  ring

/-- **DLMF 8.10.5–8.10.6 for `n = 2`**: for `a < 1` and `0 < x`, the function
`x^{1-a} e^x Γ(a, x)` lies strictly between
`x(x + 3 - a)/(x² + 2(2 - a)x + (1 - a)(2 - a))` and
`(x² + (5 - a)x + 2)/(x² + 2(3 - a)x + (2 - a)(3 - a))`. -/
theorem rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo_two (ha : a < 1) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re ∈
      Ioo (x * (x + 3 - a) / (x ^ 2 + 2 * (2 - a) * x + (1 - a) * (2 - a)))
        ((x ^ 2 + (5 - a) * x + 2) / (x ^ 2 + 2 * (3 - a) * x + (2 - a) * (3 - a))) := by
  refine ⟨lt_rpow_mul_exp_mul_upperIncompleteGamma_two ha hx,
    (rpow_mul_exp_mul_upperIncompleteGamma_lt ha hx
      (lt_rpow_mul_exp_mul_upperIncompleteGamma_two (by linarith) hx)).trans_eq ?_⟩
  have h2 : 0 < 2 - a := by linarith
  have h3 : 0 < 3 - a := by linarith
  have _ : 0 < x ^ 2 + 2 * (3 - a) * x + (2 - a) * (3 - a) := by positivity
  rw [show x ^ 2 + 2 * (2 - (a - 1)) * x + (1 - (a - 1)) * (2 - (a - 1)) =
    x ^ 2 + 2 * (3 - a) * x + (2 - a) * (3 - a) by ring]
  field_simp
  ring

/-! ### The limit of the correction factor -/

/-- **DLMF 8.10.3**: for `a ≠ 1`, the factor `ϑ` defined for large `x` by
`x^{1-a} e^x Γ(a, x) = 1 + ((a - 1)/x) ϑ(x)` tends to `1` as `x → ∞`. -/
theorem tendsto_atTop_nhds_one_of_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq {ϑ : ℝ → ℝ}
    (ha1 : a ≠ 1) (hϑ : ∀ᶠ x : ℝ in atTop,
      x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re = 1 + (a - 1) / x * ϑ x) :
    Tendsto ϑ atTop (𝓝 1) := by
  refine (Real.tendsto_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_atTop (a - 1)).congr' ?_
  filter_upwards [hϑ, eventually_gt_atTop 0] with x h hx
  rw [Real.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq_one_add a hx] at h
  exact mul_left_cancel₀ (div_ne_zero (sub_ne_zero.2 ha1) hx.ne') (add_left_cancel h)

end Complex
