/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences

/-!
# Inequalities for the upper incomplete Gamma function

For real `a` and `x > 0`, the function `N(a, x) = x^{1-a} e^x Γ(a, x)` compares `Γ(a, x)` with its
leading behaviour `x^{a-1} e^{-x}` at infinity. This file proves the bounds of DLMF 8.10.1 and
8.10.3–8.10.6 for it. The inequality 8.10.1 itself, `N(a, x) ≤ 1` for `a ≤ 1`, is
`Complex.upperIncompleteGamma_ofReal_re_le_rpow_mul_exp_neg`.

`Γ(a, x)` is the real part of `Complex.upperIncompleteGamma a x`, which is real for real `a` and
`x > 0`, so that `a` may be zero or negative.

The Padé bounds 8.10.5–8.10.6 follow from a comparison principle: `N` solves
`N' = (1 + (1 - a)/x) N - 1`, and a function `R` with values in `[0, 1]` that satisfies this
equation with `>` (or `<`) in place of `=` lies below (or above) `N`, because
`Γ(a, x) - x^{a-1} e^{-x} R(x)` is monotone with limit `0` at infinity.

## Main results

* `Complex.rpow_mul_exp_neg_le_upperIncompleteGamma_ofReal_re`: the reverse of 8.10.1, for `1 ≤ a`;
* `Complex.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq`: the recurrence
  `N(a, x) = 1 + ((a - 1)/x) N(a - 1, x)`, which identifies the factor `ϑ` of 8.10.3;
* `Complex.mem_Ioc_of_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq`: `0 < ϑ ≤ 1` for
  `a ≤ 2`, 8.10.4;
* `Complex.tendsto_atTop_of_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq`: `ϑ → 1` as
  `x → ∞`, 8.10.3;
* `Complex.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo` and
  `Complex.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo_two`: the bounds 8.10.5–8.10.6
  for `n = 1` and `n = 2`;
* `Complex.tendsto_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_atTop`: `N(a, x) → 1` as
  `x → ∞`.

## References

* [NIST Digital Library of Mathematical Functions, §8.10](https://dlmf.nist.gov/8.10)
-/

public section

open Filter Set
open scoped Topology

namespace Complex

variable {a x : ℝ}

/-! ### Elementary bounds and the correction factor `ϑ` -/

/-- The normalizing factors of `x^{1-a} e^x Γ(a, x)` cancel `x^{a-1} e^{-x}`. -/
private theorem rpow_mul_exp_mul_rpow_mul_exp_neg (a : ℝ) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (x ^ (a - 1) * Real.exp (-x)) = 1 := by
  rw [mul_mul_mul_comm, ← Real.rpow_add hx, ← Real.exp_add]
  simp

/-- **The reverse of DLMF 8.10.1**: for `1 ≤ a` and `0 < x`, `x^{a-1} e^{-x} ≤ Γ(a, x)`. -/
theorem rpow_mul_exp_neg_le_upperIncompleteGamma_ofReal_re (ha : 1 ≤ a) (hx : 0 < x) :
    x ^ (a - 1) * Real.exp (-x) ≤ (upperIncompleteGamma a x).re := by
  have h := congrArg re (upperIncompleteGamma_add_one (ofReal_mem_slitPlane.2 hx) (a - 1 : ℝ))
  rw [show ((a - 1 : ℝ) : ℂ) + 1 = a by push_cast; ring, add_re, re_ofReal_mul,
    ← ofReal_cpow hx.le, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul, ofReal_re] at h
  rw [h]
  exact le_add_of_nonneg_left (mul_nonneg (by linarith)
    (upperIncompleteGamma_ofReal_re_pos (a - 1) hx).le)

/-- DLMF 8.10.1 for the normalized function: `x^{1-a} e^x Γ(a, x) ≤ 1` for `a ≤ 1`. -/
private theorem rpow_mul_exp_mul_upperIncompleteGamma_le_one (ha : a ≤ 1) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re ≤ 1 := by
  calc _ ≤ x ^ (1 - a) * Real.exp x * (x ^ (a - 1) * Real.exp (-x)) := by
        gcongr
        exact upperIncompleteGamma_ofReal_re_le_rpow_mul_exp_neg ha hx
    _ = 1 := rpow_mul_exp_mul_rpow_mul_exp_neg a hx

/-- The recurrence DLMF 8.8.2 for the normalized function `N(a, x) = x^{1-a} e^x Γ(a, x)`:
`N(a, x) = 1 + ((a - 1)/x) N(a - 1, x)`. So the factor `ϑ` of DLMF 8.10.3 is `N(a - 1, x)`. -/
theorem rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq (a : ℝ) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re =
      1 + (a - 1) / x *
        (x ^ (1 - (a - 1)) * Real.exp x * (upperIncompleteGamma (a - 1 : ℝ) x).re) := by
  have h := congrArg re (upperIncompleteGamma_add_one (ofReal_mem_slitPlane.2 hx) (a - 1 : ℝ))
  rw [show ((a - 1 : ℝ) : ℂ) + 1 = a by push_cast; ring, add_re, re_ofReal_mul,
    ← ofReal_cpow hx.le, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul, ofReal_re] at h
  rw [h, mul_add, rpow_mul_exp_mul_rpow_mul_exp_neg a hx, show 1 - (a - 1) = 1 - a + 1 by ring,
    Real.rpow_add_one hx.ne']
  field_simp
  ring

/-- **DLMF 8.10.4**: for `a ≤ 2` and `0 < x`, the factor `ϑ` defined by DLMF 8.10.3,
`x^{1-a} e^x Γ(a, x) = 1 + ((a - 1)/x) ϑ`, satisfies `0 < ϑ ≤ 1`. At `a = 1` the equation does not
determine `ϑ`. -/
theorem mem_Ioc_of_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq {ϑ : ℝ} (ha : a ≤ 2)
    (ha1 : a ≠ 1) (hx : 0 < x)
    (hϑ : x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re = 1 + (a - 1) / x * ϑ) :
    ϑ ∈ Ioc 0 1 := by
  rw [rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq a hx] at hϑ
  rw [← mul_left_cancel₀ (div_ne_zero (sub_ne_zero.2 ha1) hx.ne') (add_left_cancel hϑ)]
  exact ⟨mul_pos (by positivity) (upperIncompleteGamma_ofReal_re_pos _ hx),
    rpow_mul_exp_mul_upperIncompleteGamma_le_one (by linarith) hx⟩

/-! ### The Padé bounds -/

/-- `x^{a-1} e^{-x} r < Γ(a, x)` says that `r < x^{1-a} e^x Γ(a, x)`. -/
private theorem lt_rpow_mul_exp_mul {r u : ℝ} (hx : 0 < x)
    (h : x ^ (a - 1) * Real.exp (-x) * r < u) : r < x ^ (1 - a) * Real.exp x * u := by
  calc r = x ^ (1 - a) * Real.exp x * (x ^ (a - 1) * Real.exp (-x) * r) := by
        rw [← mul_assoc, rpow_mul_exp_mul_rpow_mul_exp_neg a hx, one_mul]
    _ < _ := by gcongr

/-- `Γ(a, x) < x^{a-1} e^{-x} r` says that `x^{1-a} e^x Γ(a, x) < r`. -/
private theorem rpow_mul_exp_mul_lt {r u : ℝ} (hx : 0 < x)
    (h : u < x ^ (a - 1) * Real.exp (-x) * r) : x ^ (1 - a) * Real.exp x * u < r := by
  calc _ < x ^ (1 - a) * Real.exp x * (x ^ (a - 1) * Real.exp (-x) * r) := by gcongr
    _ = r := by rw [← mul_assoc, rpow_mul_exp_mul_rpow_mul_exp_neg a hx, one_mul]

/-- `x^{a-1} e^{-x} → 0` as `x → ∞`. -/
private theorem tendsto_rpow_mul_exp_neg (s : ℝ) :
    Tendsto (fun x : ℝ => x ^ s * Real.exp (-x)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos

section Comparison

variable {R R' : ℝ → ℝ}

/-- The derivative of `Γ(a, y) - y^{a-1} e^{-y} R(y)`. -/
private theorem hasDerivAt_upperIncompleteGamma_sub (a : ℝ) {y : ℝ} (hy : 0 < y)
    (hR : HasDerivAt R (R' y) y) :
    HasDerivAt (fun y : ℝ => (upperIncompleteGamma a y).re - y ^ (a - 1) * Real.exp (-y) * R y)
      (-(y ^ (a - 1) * Real.exp (-y) * (1 + R' y - (1 + (1 - a) / y) * R y))) y := by
  refine ((hasDerivAt_upperIncompleteGamma_ofReal_re a hy).fun_sub
    (((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hy.ne')).fun_mul
      (hasDerivAt_neg y).exp).fun_mul hR)).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne' (a - 1)]
  field_simp
  ring

/-- `Γ(a, y) - y^{a-1} e^{-y} R(y)` tends to `0` when `R` takes values in `[0, 1]`. -/
private theorem tendsto_upperIncompleteGamma_sub (a : ℝ) (hR : ∀ y, 0 < y → R y ∈ Icc 0 1) :
    Tendsto (fun y : ℝ => (upperIncompleteGamma a y).re - y ^ (a - 1) * Real.exp (-y) * R y)
      atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => y ^ (a - 1) * Real.exp (-y) * R y) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_mul_exp_neg (a - 1)) <;>
      filter_upwards [eventually_gt_atTop 0] with y hy
    · have := (hR y hy).1
      positivity
    · exact mul_le_of_le_one_right (by positivity) (hR y hy).2
  simpa using (tendsto_upperIncompleteGamma_ofReal_re_atTop a).sub h

/-- **Lower comparison.** The function `N(y) = y^{1-a} e^y Γ(a, y)` solves
`N' = (1 + (1 - a)/y) N - 1`; if `R` satisfies `R' > (1 + (1 - a)/y) R - 1`, then `R < N`. -/
private theorem lt_rpow_mul_exp_mul_upperIncompleteGamma (hR : ∀ y, 0 < y → HasDerivAt R (R' y) y)
    (hR01 : ∀ y, 0 < y → R y ∈ Icc 0 1)
    (h : ∀ y, 0 < y → 0 < 1 + R' y - (1 + (1 - a) / y) * R y) (hx : 0 < x) :
    R x < x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re := by
  have key := TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_neg (x := x)
    (f := fun y : ℝ => (upperIncompleteGamma a y).re - y ^ (a - 1) * Real.exp (-y) * R y)
    (fun y hy => (hasDerivAt_upperIncompleteGamma_sub a (hx.trans_le hy)
      (hR y (hx.trans_le hy))).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_upperIncompleteGamma_sub a (hx.trans hy) (hR y (hx.trans hy)))
    (tendsto_upperIncompleteGamma_sub a hR01) fun y hy => by
      have hy := hx.trans hy
      have := h y hy
      exact neg_lt_zero.2 (by positivity)
  exact lt_rpow_mul_exp_mul hx (sub_pos.1 key)

/-- **Upper comparison**, the reverse of the lower one. -/
private theorem rpow_mul_exp_mul_upperIncompleteGamma_lt (hR : ∀ y, 0 < y → HasDerivAt R (R' y) y)
    (hR01 : ∀ y, 0 < y → R y ∈ Icc 0 1)
    (h : ∀ y, 0 < y → 1 + R' y - (1 + (1 - a) / y) * R y < 0) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re < R x := by
  have key := TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_neg (x := x)
    (f := fun y : ℝ => -((upperIncompleteGamma a y).re - y ^ (a - 1) * Real.exp (-y) * R y))
    (fun y hy => (hasDerivAt_upperIncompleteGamma_sub a (hx.trans_le hy)
      (hR y (hx.trans_le hy))).fun_neg.continuousAt.continuousWithinAt)
    (fun y hy => (hasDerivAt_upperIncompleteGamma_sub a (hx.trans hy) (hR y (hx.trans hy))).fun_neg)
    (by simpa only [neg_zero] using (tendsto_upperIncompleteGamma_sub a hR01).neg) fun y hy => by
      have hy := hx.trans hy
      rw [neg_neg]
      exact mul_neg_of_pos_of_neg (by positivity) (h y hy)
  exact rpow_mul_exp_mul_lt hx (sub_neg.1 (neg_pos.1 key))

end Comparison

/-- **DLMF 8.10.5–8.10.6 for `n = 1`**: for `a < 1` and `0 < x`,
`x/(x + 1 - a) < x^{1-a} e^x Γ(a, x) < (x + 1)/(x + 2 - a)`. -/
theorem rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo (ha : a < 1) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re ∈
      Ioo (x / (x + 1 - a)) ((x + 1) / (x + 2 - a)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 1 - b := ⟨1 - a, by ring⟩
  have hb : 0 < b := by linarith
  constructor
  · refine lt_rpow_mul_exp_mul_upperIncompleteGamma (R := fun y => y / (y + 1 - (1 - b)))
      (R' := fun y => b / (y + b) ^ 2) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) hx
    · refine ((hasDerivAt_id' y).fun_div (((hasDerivAt_id' y).add_const 1).sub_const (1 - b))
        (by linarith)).congr_deriv ?_
      rw [show y + 1 - (1 - b) = y + b by ring]
      ring
    · exact ⟨div_nonneg hy.le (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
    · rw [show y + 1 - (1 - b) = y + b by ring]
      suffices h : 1 + b / (y + b) ^ 2 - (1 + (1 - (1 - b)) / y) * (y / (y + b)) =
          b / (y + b) ^ 2 by rw [h]; positivity
      field_simp
      ring
  · refine rpow_mul_exp_mul_upperIncompleteGamma_lt (R := fun y => (y + 1) / (y + 2 - (1 - b)))
      (R' := fun y => b / (y + 1 + b) ^ 2) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) hx
    · refine (((hasDerivAt_id' y).add_const 1).fun_div
        (((hasDerivAt_id' y).add_const 2).sub_const (1 - b)) (by linarith)).congr_deriv ?_
      rw [show y + 2 - (1 - b) = y + 1 + b by ring]
      ring
    · exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
    · rw [show y + 2 - (1 - b) = y + 1 + b by ring]
      suffices h : 1 + b / (y + 1 + b) ^ 2 - (1 + (1 - (1 - b)) / y) * ((y + 1) / (y + 1 + b)) =
          -(b * (1 + b) / (y * (y + 1 + b) ^ 2)) by rw [h]; exact neg_lt_zero.2 (by positivity)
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
  refine lt_rpow_mul_exp_mul_upperIncompleteGamma (R := fun y => y * (y + 3 - (1 - b)) / D y)
    (fun y hy => (hN' y).fun_div (hD' y) (hDpos hy).ne') (fun y hy => ⟨?_, ?_⟩)
    (fun y hy => ?_) hx
  · exact div_nonneg (mul_nonneg hy.le (by linarith)) (hDpos hy).le
  · refine div_le_one_of_le₀ ?_ (hDpos hy).le
    have := mul_pos hb hy
    have := mul_pos hb hb
    simp only [hD]
    nlinarith
  · have h0 := hDpos hy
    suffices h : 1 + ((2 * y + 2 + b) * D y - y * (y + 3 - (1 - b)) * (2 * y + 2 * (1 + b))) /
        D y ^ 2 - (1 + (1 - (1 - b)) / y) * (y * (y + 3 - (1 - b)) / D y) =
        2 * b * (b + 1) / D y ^ 2 by rw [h]; positivity
    field_simp
    simp only [hD]
    ring

/-- The right inequality in DLMF 8.10.5 for `n = 2`. -/
private theorem rpow_mul_exp_mul_upperIncompleteGamma_lt_two (ha : a < 1) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re <
      (x ^ 2 + (5 - a) * x + 2) / (x ^ 2 + 2 * (3 - a) * x + (2 - a) * (3 - a)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 1 - b := ⟨1 - a, by ring⟩
  have hb : 0 < b := by linarith
  set D : ℝ → ℝ := fun y => y ^ 2 + 2 * (3 - (1 - b)) * y + (2 - (1 - b)) * (3 - (1 - b))
    with hD
  have hDpos {y : ℝ} (hy : 0 < y) : 0 < D y := by
    rw [show D y = y ^ 2 + 2 * (2 + b) * y + (1 + b) * (2 + b) by rw [hD]; ring]
    positivity
  have hD' (y : ℝ) : HasDerivAt D (2 * y + 2 * (2 + b)) y :=
    (((hasDerivAt_pow 2 y).add ((hasDerivAt_id' y).const_mul _)).add_const _).congr_deriv
      (by push_cast; ring)
  have hN' (y : ℝ) : HasDerivAt (fun y => y ^ 2 + (5 - (1 - b)) * y + 2) (2 * y + (4 + b)) y :=
    (((hasDerivAt_pow 2 y).fun_add ((hasDerivAt_id' y).const_mul _)).add_const _).congr_deriv
      (by push_cast; ring)
  refine rpow_mul_exp_mul_upperIncompleteGamma_lt
    (R := fun y => (y ^ 2 + (5 - (1 - b)) * y + 2) / D y)
    (fun y hy => (hN' y).fun_div (hD' y) (hDpos hy).ne') (fun y hy => ⟨?_, ?_⟩)
    (fun y hy => ?_) hx
  · have := mul_pos hb hy
    exact div_nonneg (by nlinarith) (hDpos hy).le
  · refine div_le_one_of_le₀ ?_ (hDpos hy).le
    have := mul_pos hb hy
    have := mul_pos hb hb
    simp only [hD]
    nlinarith
  · have h0 := hDpos hy
    suffices h : 1 + ((2 * y + (4 + b)) * D y -
        (y ^ 2 + (5 - (1 - b)) * y + 2) * (2 * y + 2 * (2 + b))) /
        D y ^ 2 - (1 + (1 - (1 - b)) / y) * ((y ^ 2 + (5 - (1 - b)) * y + 2) / D y) =
        -(2 * b * (b + 1) * (b + 2) / (y * D y ^ 2)) by
      rw [h]; exact neg_lt_zero.2 (by positivity)
    field_simp
    simp only [hD]
    ring

/-- **DLMF 8.10.5–8.10.6 for `n = 2`**: for `a < 1` and `0 < x`, the function
`x^{1-a} e^x Γ(a, x)` lies strictly between
`x(x + 3 - a)/(x² + 2(2 - a)x + (1 - a)(2 - a))` and
`(x² + (5 - a)x + 2)/(x² + 2(3 - a)x + (2 - a)(3 - a))`. -/
theorem rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo_two (ha : a < 1) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re ∈
      Ioo (x * (x + 3 - a) / (x ^ 2 + 2 * (2 - a) * x + (1 - a) * (2 - a)))
        ((x ^ 2 + (5 - a) * x + 2) / (x ^ 2 + 2 * (3 - a) * x + (2 - a) * (3 - a))) :=
  ⟨lt_rpow_mul_exp_mul_upperIncompleteGamma_two ha hx,
    rpow_mul_exp_mul_upperIncompleteGamma_lt_two ha hx⟩

/-- `x^{1-a} e^x Γ(a, x) → 1` as `x → ∞`, for every real `a`. -/
theorem tendsto_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_atTop (a : ℝ) :
    Tendsto (fun x : ℝ => x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re) atTop
      (𝓝 1) := by
  -- For `a < 1` this is squeezed by DLMF 8.10.5; the recurrence raises `a` by `1`.
  obtain ⟨n, hn⟩ := exists_nat_gt a
  induction n generalizing a with
  | zero =>
    have ha : a < 1 := by rw [Nat.cast_zero] at hn; linarith
    have h : Tendsto (fun x : ℝ => x / (x + 1 - a)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ => (1 - a) / (x + (1 - a))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
      refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).congr' ?_ |>.trans (by simp)
      filter_upwards [eventually_gt_atTop 0] with x hx
      have : x + (1 - a) ≠ 0 := by linarith
      rw [add_sub_assoc]
      field_simp
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with x hx
    · exact (rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo ha hx).1.le
    · exact rpow_mul_exp_mul_upperIncompleteGamma_le_one ha.le hx
  | succ n ih =>
    have h := (((tendsto_const_nhds (x := a - 1)).div_atTop tendsto_id).mul
      (ih (a - 1) (by push_cast at hn; linarith))).const_add 1
    rw [zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq a hx).symm

/-- **DLMF 8.10.3**: for `a ≠ 1`, the factor `ϑ` defined for `0 < x` by
`x^{1-a} e^x Γ(a, x) = 1 + ((a - 1)/x) ϑ(x)` tends to `1` as `x → ∞`. -/
theorem tendsto_atTop_of_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq {ϑ : ℝ → ℝ}
    (ha1 : a ≠ 1) (hϑ : ∀ x, 0 < x →
      x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re = 1 + (a - 1) / x * ϑ x) :
    Tendsto ϑ atTop (𝓝 1) := by
  refine (tendsto_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_atTop (a - 1)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h := hϑ x hx
  rw [rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq a hx] at h
  exact mul_left_cancel₀ (div_ne_zero (sub_ne_zero.2 ha1) hx.ne') (add_left_cancel h)

end Complex
