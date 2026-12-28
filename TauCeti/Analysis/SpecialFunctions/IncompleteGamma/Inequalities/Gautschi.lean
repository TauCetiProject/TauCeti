/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gautschi's inequalities for the upper incomplete Gamma function

For `0 < a < 1` and `x > 0`, DLMF 8.10.9–8.10.10 bound `x^{1-a} e^x Γ(a, x)` between two values of
`(x/(a c)) ((1 + c/x)^a - 1)`: the lower bound has `c = 2`, and the upper bound has
`c = Γ(1 + a)^{1/(a-1)}`.

Dividing by `x^{1-a} e^x`, the claim compares `Γ(a, x)` with
`G(x) = e^{-x} ((x + c)^a - x^a)/(a c)`. Both tend to `0` at infinity. The derivative of
`Γ(a, x) - G(x)` has the sign of an explicit logarithm, whose own derivative has the sign of the
affine function `(c - 2) x + (c - a)(c - 1)`. For `c = 2` the difference decreases to `0`. The other
value of `c` is the one for which `G(0) = Γ(a)`, so that the difference vanishes at both ends.

## Main results

* `Complex.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo_gautschi`: DLMF 8.10.10.

## References

* [NIST Digital Library of Mathematical Functions, §8.10](https://dlmf.nist.gov/8.10)
* W. Gautschi, *Some elementary inequalities relating to the gamma and incomplete gamma function*,
  J. Math. and Phys. 38 (1959), 77–81.
-/

public section

open Filter Set
open scoped Topology

namespace Complex

variable {a c x y z : ℝ}

/-- The logarithmic form of the sign of the derivative of `Γ(a, y) - G(y)`, where
`G(y) = e^{-y} ((y + c)^a - y^a)/(a c)`. -/
private noncomputable def gautschiLog (a c y : ℝ) : ℝ :=
  Real.log (y + (c - a)) - Real.log (y + a * (c - 1)) -
    (1 - a) * (Real.log (y + c) - Real.log y)

private theorem hasDerivAt_gautschiLog (ha : 0 < a) (ha1 : a < 1) (hc : 1 ≤ c) (hy : 0 < y) :
    HasDerivAt (gautschiLog a c)
      (a * (1 - a) * c / (y * (y + c) * ((y + (c - a)) * (y + a * (c - 1)))) *
        ((c - 2) * y + (c - a) * (c - 1))) y := by
  have h1 : 0 < y + (c - a) := by linarith
  have h2 : 0 < y + a * (c - 1) := by nlinarith
  have h3 : 0 < y + c := by linarith
  refine (((((hasDerivAt_id' y).add_const _).log h1.ne').fun_sub
    (((hasDerivAt_id' y).add_const _).log h2.ne')).fun_sub
    ((((hasDerivAt_id' y).add_const c).log h3.ne').fun_sub
      (Real.hasDerivAt_log hy.ne') |>.const_mul (1 - a))).congr_deriv ?_
  field_simp
  ring

private theorem tendsto_gautschiLog (a c : ℝ) : Tendsto (gautschiLog a c) atTop (𝓝 0) := by
  have h := ((Real.tendsto_log_comp_add_sub_log (c - a)).sub
    (Real.tendsto_log_comp_add_sub_log (a * (c - 1)))).sub
    ((Real.tendsto_log_comp_add_sub_log c).const_mul (1 - a))
  simp only [mul_zero, sub_zero] at h
  exact h.congr fun y => by rw [gautschiLog]; ring

/-- For `1 ≤ c`, once `gautschiLog` is nonnegative it is positive from then on. -/
private theorem gautschiLog_pos (ha : 0 < a) (ha1 : a < 1) (hc : 1 ≤ c) (hy : 0 < y) (hyz : y < z)
    (h : 0 ≤ gautschiLog a c y) : 0 < gautschiLog a c z := by
  have hz := hy.trans hyz
  have hP {w : ℝ} (hw : 0 < w) :
      0 < a * (1 - a) * c / (w * (w + c) * ((w + (c - a)) * (w + a * (c - 1)))) := by
    have h1 : 0 < w + (c - a) := by linarith
    have _ : 0 < w + a * (c - 1) := by nlinarith
    have _ : 0 < 1 - a := by linarith
    positivity
  have hk : 0 ≤ (c - a) * (c - 1) := mul_nonneg (by linarith) (by linarith)
  rcases le_or_gt ((c - 2) * z + (c - a) * (c - 1)) 0 with hs | hs
  · refine TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_neg
      (fun w hw => (hasDerivAt_gautschiLog ha ha1 hc
        (hz.trans_le hw)).continuousAt.continuousWithinAt)
      (fun w hw => hasDerivAt_gautschiLog ha ha1 hc (hz.trans hw)) (tendsto_gautschiLog a c)
      fun w hw => mul_neg_of_pos_of_neg (hP (hz.trans hw)) ?_
    have : c < 2 := by
      by_contra! h2
      rcases h2.eq_or_lt with rfl | h2 <;> nlinarith
    nlinarith
  · refine h.trans_lt (TauCeti.lt_of_hasDerivAt_pos hyz
      (fun w hw => (hasDerivAt_gautschiLog ha ha1 hc
        (hy.trans_le hw.1)).continuousAt.continuousWithinAt)
      (fun w hw => hasDerivAt_gautschiLog ha ha1 hc (hy.trans hw.1))
      fun w hw => mul_pos (hP (hy.trans hw.1)) ?_)
    rcases le_or_gt 2 c with h2 | h2
    · have hw := hy.trans hw.1
      rcases hk.eq_or_lt with hk | hk
      · nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h2) hw.le]
    · nlinarith [hw.2]

/-- For `c = 2`, `gautschiLog` increases to `0`, so it is negative. -/
private theorem gautschiLog_two_neg (ha : 0 < a) (ha1 : a < 1) (hy : 0 < y) :
    gautschiLog a 2 y < 0 := by
  refine neg_pos.1 (TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_neg
    (f := fun w => -gautschiLog a 2 w)
    (fun w hw => (hasDerivAt_gautschiLog ha ha1 one_le_two
      (hy.trans_le hw)).fun_neg.continuousAt.continuousWithinAt)
    (fun w hw => (hasDerivAt_gautschiLog ha ha1 one_le_two (hy.trans hw)).fun_neg)
    (by simpa only [neg_zero] using (tendsto_gautschiLog a 2).neg) fun w hw => ?_)
  have hw := hy.trans hw
  have _ : 0 < w + (2 - a) := by linarith
  have _ : 0 < 1 - a := by linarith
  have h3 : (2 - 2) * w + (2 - a) * (2 - 1) = 2 - a := by ring
  have h4 : 0 < 2 - a := by linarith
  have _ : 0 < w + a * (2 - 1) := by linarith
  rw [h3]
  exact neg_lt_zero.2 (by positivity)

/-- The derivative of `Γ(a, y) - e^{-y} ((y + c)^a - y^a)/(a c)`, factored so that its sign is
that of `gautschiLog a c y`. -/
private theorem hasDerivAt_gautschi (ha : 0 < a) (ha1 : a < 1) (hc : 1 ≤ c) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => (upperIncompleteGamma a y).re -
        Real.exp (-y) * ((y + c) ^ a - y ^ a) / (a * c))
      (Real.exp (-y) / (a * c) * (y ^ (a - 1) * (y + a * (c - 1))) *
        (Real.exp (gautschiLog a c y) - 1)) y := by
  have h1 : 0 < y + (c - a) := by linarith
  have h2 : 0 < y + a * (c - 1) := by nlinarith
  have h3 : 0 < y + c := by linarith
  have hc0 : c ≠ 0 := by linarith
  have hexp : y ^ (a - 1) * (y + a * (c - 1)) * Real.exp (gautschiLog a c y) =
      (y + c) ^ (a - 1) * (y + (c - a)) := by
    have _ := Real.rpow_pos_of_pos h3 (a - 1)
    have _ := Real.rpow_pos_of_pos hy (a - 1)
    have epow : Real.exp ((1 - a) * (Real.log (y + c) - Real.log y)) =
        y ^ (a - 1) / (y + c) ^ (a - 1) := by
      rw [Real.rpow_def_of_pos h3, Real.rpow_def_of_pos hy, ← Real.exp_sub]
      ring_nf
    have elog : Real.exp (gautschiLog a c y) =
        (y + (c - a)) / (y + a * (c - 1)) / (y ^ (a - 1) / (y + c) ^ (a - 1)) := by
      rw [gautschiLog, Real.exp_sub, Real.exp_sub, Real.exp_log h1, Real.exp_log h2, epow]
    rw [elog]
    field_simp
  refine ((hasDerivAt_upperIncompleteGamma_ofReal_re a hy).fun_sub
    (((hasDerivAt_neg y).exp.fun_mul ((((hasDerivAt_id' y).add_const c).rpow_const
      (p := a) (Or.inl h3.ne')).fun_sub (Real.hasDerivAt_rpow_const (p := a)
        (Or.inl hy.ne')))).div_const (a * c))).congr_deriv ?_
  have e1 : (y + c) ^ a = (y + c) ^ (a - 1) * (y + c) := by
    rw [← Real.rpow_add_one h3.ne', sub_add_cancel]
  have e2 : y ^ a = y ^ (a - 1) * y := by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  rw [show Real.exp (-y) / (a * c) * (y ^ (a - 1) * (y + a * (c - 1))) *
      (Real.exp (gautschiLog a c y) - 1) = Real.exp (-y) / (a * c) *
        ((y + c) ^ (a - 1) * (y + (c - a)) - y ^ (a - 1) * (y + a * (c - 1))) by
    rw [← hexp]; ring, e1, e2]
  field_simp
  ring

private theorem tendsto_gautschi (a c : ℝ) :
    Tendsto (fun y : ℝ => (upperIncompleteGamma a y).re -
      Real.exp (-y) * ((y + c) ^ a - y ^ a) / (a * c)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => x ^ a * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 one_pos
  have h1 := (h0.comp (tendsto_atTop_add_const_right atTop c tendsto_id)).const_mul (Real.exp c)
  have h2 := (tendsto_upperIncompleteGamma_ofReal_re_atTop a).sub
    ((h1.sub h0).div_const (a * c))
  simp only [mul_zero, sub_zero, zero_div] at h2
  refine h2.congr fun y => ?_
  simp only [Function.comp_apply, id]
  rw [neg_add, Real.exp_add, Real.exp_neg c]
  field_simp

/-- `x^{1-a} e^x` times `e^{-x} ((x + c)^a - x^a)/(a c)` is `(x/(a c)) ((1 + c/x)^a - 1)`. -/
private theorem rpow_mul_exp_mul_gautschi (hc : 0 ≤ c) (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (Real.exp (-x) * ((x + c) ^ a - x ^ a) / (a * c)) =
      x / (a * c) * ((1 + c / x) ^ a - 1) := by
  rw [show 1 + c / x = (x + c) / x by field_simp, Real.div_rpow (by linarith) hx.le,
    Real.rpow_sub hx, Real.rpow_one, Real.exp_neg]
  have := Real.rpow_pos_of_pos hx a
  field_simp

/-- The factor of `hasDerivAt_gautschi` in front of `e^{gautschiLog} - 1` is positive. -/
private theorem gautschiFactor_pos (ha : 0 < a) (hc : 1 ≤ c) (hy : 0 < y) :
    0 < Real.exp (-y) / (a * c) * (y ^ (a - 1) * (y + a * (c - 1))) := by
  have : 0 < y + a * (c - 1) := by nlinarith
  positivity

/-- For `c = 2`, `Γ(a, y) - G(y)` decreases to `0`. -/
private theorem gautschi_two_lt_upperIncompleteGamma (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x) :
    Real.exp (-x) * ((x + 2) ^ a - x ^ a) / (a * 2) < (upperIncompleteGamma a x).re :=
  sub_pos.1 (TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_neg (x := x)
    (f := fun y : ℝ => (upperIncompleteGamma a y).re -
      Real.exp (-y) * ((y + 2) ^ a - y ^ a) / (a * 2))
    (fun _ hy => (hasDerivAt_gautschi ha ha1 one_le_two
      (hx.trans_le hy)).continuousAt.continuousWithinAt)
    (fun _ hy => hasDerivAt_gautschi ha ha1 one_le_two (hx.trans hy)) (tendsto_gautschi a 2)
    fun _ hy => mul_neg_of_pos_of_neg (gautschiFactor_pos ha one_le_two (hx.trans hy))
      (sub_neg.2 (Real.exp_lt_one_iff.2 (gautschiLog_two_neg ha ha1 (hx.trans hy)))))

/-- If `c^{a-1} = a Γ(a)`, then `Γ(a, y) - G(y)` vanishes at `y = 0` and at infinity, and
its derivative is positive beyond any point where it is nonnegative. So the difference is negative
in between. -/
private theorem upperIncompleteGamma_lt_gautschi (ha : 0 < a) (ha1 : a < 1) (hc : 1 ≤ c)
    (hca : c ^ (a - 1) = a * Real.Gamma a) (hx : 0 < x) :
    (upperIncompleteGamma a x).re < Real.exp (-x) * ((x + c) ^ a - x ^ a) / (a * c) := by
  refine sub_neg.1 (neg_pos.1 ?_)
  refine TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_nonpos_imp_neg (a := 0)
    (f := fun y : ℝ => -((upperIncompleteGamma a y).re -
      Real.exp (-y) * ((y + c) ^ a - y ^ a) / (a * c))) hx ?_
    (fun y hy => (hasDerivAt_gautschi ha ha1 hc hy).fun_neg) ?_
    (by simpa only [neg_zero] using (tendsto_gautschi a c).neg) fun y z hy hyz h => ?_
  · refine ((continuous_re.comp_continuousOn
      (continuousOn_upperIncompleteGamma_ofReal a (by simpa using ha))).sub
      (Continuous.continuousOn ?_)).neg
    have _ : Continuous fun y : ℝ => (y + c) ^ a :=
      (continuous_id.add continuous_const).rpow_const fun _ => Or.inr ha.le
    have _ : Continuous fun y : ℝ => y ^ a := continuous_id.rpow_const fun _ => Or.inr ha.le
    fun_prop
  · have h0 : (upperIncompleteGamma a (0 : ℝ)).re = Real.Gamma a := by
      rw [ofReal_zero, upperIncompleteGamma_zero_right (by simpa using ha), Gamma_ofReal,
        ofReal_re]
    have hc0 : c ≠ 0 := by linarith
    have hcpow : c ^ a = a * Real.Gamma a * c := by
      simpa [hca] using Real.rpow_add_one hc0 (a - 1)
    simp only [h0, neg_zero, Real.exp_zero, one_mul, zero_add, Real.zero_rpow ha.ne', sub_zero,
      hcpow]
    field_simp
    simp
  · have h1 : 0 ≤ gautschiLog a c y := by
      by_contra! hneg
      have := mul_neg_of_pos_of_neg (gautschiFactor_pos ha hc hy)
        (sub_neg.2 (Real.exp_lt_one_iff.2 hneg))
      linarith
    exact neg_lt_zero.2 (mul_pos (gautschiFactor_pos ha hc (hy.trans hyz))
      (sub_pos.2 (Real.one_lt_exp_iff.2 (gautschiLog_pos ha ha1 hc hy hyz h1))))

/-- **Gautschi's inequalities, DLMF 8.10.10**: for `0 < a < 1` and `0 < x`, with
`c = Γ(1 + a)^{1/(a-1)}` (DLMF 8.10.9),
`(x/(2a)) ((1 + 2/x)^a - 1) < x^{1-a} e^x Γ(a, x) < (x/(a c)) ((1 + c/x)^a - 1)`. -/
theorem rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo_gautschi (ha : 0 < a) (ha1 : a < 1)
    (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re ∈
      Ioo (x / (2 * a) * ((1 + 2 / x) ^ a - 1))
        (x / (a * Real.Gamma (1 + a) ^ (1 / (a - 1))) *
          ((1 + Real.Gamma (1 + a) ^ (1 / (a - 1)) / x) ^ a - 1)) := by
  constructor
  · rw [mul_comm 2 a, ← rpow_mul_exp_mul_gautschi zero_le_two hx]
    exact mul_lt_mul_of_pos_left (gautschi_two_lt_upperIncompleteGamma ha ha1 hx) (by positivity)
  · set c := Real.Gamma (1 + a) ^ (1 / (a - 1)) with hcdef
    have hG : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
    have hc : 1 ≤ c := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hG
      (Real.Gamma_le_one_of_mem_Icc ⟨by linarith, by linarith⟩)
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
    have hca : c ^ (a - 1) = a * Real.Gamma a := by
      rw [hcdef, ← Real.rpow_mul hG.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one,
        add_comm, Real.Gamma_add_one ha.ne']
    rw [← rpow_mul_exp_mul_gautschi (by linarith) hx]
    exact mul_lt_mul_of_pos_left (upperIncompleteGamma_lt_gautschi ha ha1 hc hca hx) (by positivity)

end Complex
