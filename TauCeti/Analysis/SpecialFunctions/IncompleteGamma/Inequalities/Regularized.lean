/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.LogDivOneSubExpNeg
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Inequalities for the regularized incomplete Gamma functions

This file proves DLMF 8.10.11–8.10.13.

For `a > 0`, Alzer's inequalities 8.10.11–8.10.12 bound `P(a, x) = γ(a, x)/Γ(a)` between
`(1 - e^{-x})^a` and `(1 - e^{-dx})^a`, where `d = Γ(1 + a)^{-1/a}`. The first is the lower bound
for `0 < a < 1`, and the second for `a > 1`. In both cases the inequalities are strict for `x > 0`,
and at `a = 1` all three terms are `1 - e^{-x}`. They are stated for the real function
`TauCeti.regularizedGamma`, which agrees with `Complex.regularizedGamma` by
`Complex.regularizedGamma_ofReal`. In the proof,
`P(a, x) - (1 - e^{-cx})^a` vanishes at `x = 0` and at infinity, and its derivative changes sign at
most once, by the monotonicity of `log (u/(1 - e^{-u}))` and of its quotient by `u`.

The inequalities 8.10.13, `Γ(n, n)/Γ(n) < 1/2 < Γ(n, n - 1)/Γ(n)` for integers `n ≥ 1`, are proved
for real parameters: the first for `a > 0` and the second for `a ≥ 1`. They locate the median of the
Gamma distribution with shape parameter `a` between `a - 1` and `a`. The first proof compares
`t^a e^{-t}` at `t > a` and at the reciprocal point `a²/t`, on the two sides of its maximum `t = a`.
The second, for `a > 1`, compares `t^{a-1} e^{-t}` at the points `a - 1 ± s`, on the two sides of
its maximum `t = a - 1`.

## Main results

* `TauCeti.regularizedGamma_mem_Ioo_of_lt_one` and `TauCeti.regularizedGamma_mem_Ioo_of_one_lt`:
  Alzer's inequalities, DLMF 8.10.11–8.10.12;
* `Complex.upperIncompleteGamma_self_ofReal_re_div_Gamma_lt_half` and
  `Complex.half_lt_upperIncompleteGamma_sub_one_ofReal_re_div_Gamma`: DLMF 8.10.13.

## References

* [NIST Digital Library of Mathematical Functions, §8.10](https://dlmf.nist.gov/8.10)
* H. Alzer, *On some inequalities for the incomplete gamma function*, Math. Comp. 66 (1997),
  771–778.
-/

public section

open Filter Set
open scoped Topology

variable {a c x y z : ℝ}

namespace TauCeti

/-! ### Alzer's inequalities -/

/-- The logarithm of the ratio of the derivatives of `P(a, y)` and `(1 - e^{-cy})^a`. -/
private noncomputable def alzerLog (a c y : ℝ) : ℝ :=
  (a - 1) * Real.log (c * y / (1 - Real.exp (-(c * y)))) + (c - 1) * y -
    (a * Real.log c + Real.log (Real.Gamma (a + 1)))

/-- The derivative of `P(a, y) - (1 - e^{-cy})^a`, factored so that its sign is that of
`alzerLog a c y`. -/
private theorem hasDerivAt_regularizedGamma_sub (ha : 0 < a) (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (fun y => regularizedGamma a y - (1 - Real.exp (-(c * y))) ^ a)
      (a * c * Real.exp (-(c * y)) * (1 - Real.exp (-(c * y))) ^ (a - 1) *
        (Real.exp (alzerLog a c y) - 1)) y := by
  have hcy := mul_pos hc hy
  have h1 := Real.one_sub_exp_neg_pos hcy
  have _ := Real.Gamma_pos_of_pos ha
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)
  have hexp : a * c * Real.exp (-(c * y)) * (1 - Real.exp (-(c * y))) ^ (a - 1) *
      Real.exp (alzerLog a c y) = y ^ (a - 1) * Real.exp (-y) / Real.Gamma a := by
    have e1 : Real.exp ((c - 1) * y) * Real.exp (-(c * y)) = Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : c ^ a = c ^ (a - 1) * c := Real.rpow_eq_rpow_sub_one_mul hc.le ha.ne'
    have epow : Real.exp ((a - 1) * Real.log (c * y / (1 - Real.exp (-(c * y))))) =
        c ^ (a - 1) * y ^ (a - 1) / (1 - Real.exp (-(c * y))) ^ (a - 1) := by
      rw [← Real.mul_rpow hc.le hy.le, ← Real.div_rpow hcy.le h1.le,
        Real.rpow_def_of_pos (by positivity), mul_comm]
    have econst : Real.exp (a * Real.log c + Real.log (Real.Gamma (a + 1))) =
        c ^ (a - 1) * c * (a * Real.Gamma a) := by
      rw [Real.exp_add, Real.exp_log hG1, Real.Gamma_add_one ha.ne', ← e2,
        Real.rpow_def_of_pos hc, mul_comm a]
    have elog : Real.exp (alzerLog a c y) =
        c ^ (a - 1) * y ^ (a - 1) / (1 - Real.exp (-(c * y))) ^ (a - 1) *
          Real.exp ((c - 1) * y) / (c ^ (a - 1) * c * (a * Real.Gamma a)) := by
      rw [alzerLog, Real.exp_sub, Real.exp_add, epow, econst]
    have := Real.rpow_pos_of_pos h1 (a - 1)
    have := Real.rpow_pos_of_pos hc (a - 1)
    rw [elog, ← e1]
    field_simp
  refine ((hasDerivAt_regularizedGamma ha hy).fun_sub ((((hasDerivAt_id' y).const_mul c).fun_neg.exp
    |>.const_sub 1).rpow_const (p := a) (Or.inl h1.ne'))).congr_deriv ?_
  rw [mul_sub, hexp]
  ring

private theorem continuous_regularizedGamma_sub (ha : 0 < a) (c : ℝ) :
    Continuous fun y => regularizedGamma a y - (1 - Real.exp (-(c * y))) ^ a :=
  (continuous_regularizedGamma a).sub
    (Continuous.rpow_const (by fun_prop) fun _ => Or.inr ha.le)

private theorem tendsto_regularizedGamma_sub (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun y => regularizedGamma a y - (1 - Real.exp (-(c * y))) ^ a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y => 1 - Real.exp (-(c * y))) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_sub 1
  simpa using (tendsto_regularizedGamma_atTop ha).sub
    (h1.rpow_const (p := a) (Or.inl one_ne_zero))

/-- The factor of `hasDerivAt_regularizedGamma_sub` in front of `e^{alzerLog} - 1` is positive. -/
private theorem alzerFactor_pos (ha : 0 < a) (hc : 0 < c) (hy : 0 < y) :
    0 < a * c * Real.exp (-(c * y)) * (1 - Real.exp (-(c * y))) ^ (a - 1) := by
  have := Real.one_sub_exp_neg_pos (mul_pos hc hy)
  positivity

/-- If `alzerLog` is negative beyond any point where it is nonpositive, then
`(1 - e^{-cx})^a < P(a, x)`. -/
private theorem one_sub_exp_neg_rpow_lt_regularizedGamma (ha : 0 < a) (hc : 0 < c)
    (h : ∀ y z, 0 < y → y < z → alzerLog a c y ≤ 0 → alzerLog a c z < 0) (hx : 0 < x) :
    (1 - Real.exp (-(c * x))) ^ a < regularizedGamma a x := by
  refine sub_pos.1 (lt_of_tendsto_atTop_of_hasDerivAt_nonpos_imp_neg (a := 0)
    (f := fun y => regularizedGamma a y - (1 - Real.exp (-(c * y))) ^ a) hx
    (continuous_regularizedGamma_sub ha c).continuousOn
    (fun y hy => hasDerivAt_regularizedGamma_sub ha hc hy) (by simp [Real.zero_rpow ha.ne'])
    (tendsto_regularizedGamma_sub ha hc) fun y z hy hyz hle => ?_)
  refine mul_neg_of_pos_of_neg (alzerFactor_pos ha hc (hy.trans hyz))
    (sub_neg.2 (Real.exp_lt_one_iff.2 (h y z hy hyz ?_)))
  by_contra! hpos
  exact hle.not_gt (mul_pos (alzerFactor_pos ha hc hy) (sub_pos.2 (Real.one_lt_exp_iff.2 hpos)))

/-- If `alzerLog` is positive beyond any point where it is nonnegative, then
`P(a, x) < (1 - e^{-cx})^a`. -/
private theorem regularizedGamma_lt_one_sub_exp_neg_rpow (ha : 0 < a) (hc : 0 < c)
    (h : ∀ y z, 0 < y → y < z → 0 ≤ alzerLog a c y → 0 < alzerLog a c z) (hx : 0 < x) :
    regularizedGamma a x < (1 - Real.exp (-(c * x))) ^ a := by
  refine sub_neg.1 (neg_pos.1 (lt_of_tendsto_atTop_of_hasDerivAt_nonpos_imp_neg (a := 0)
    (f := fun y => -(regularizedGamma a y - (1 - Real.exp (-(c * y))) ^ a)) hx
    (continuous_regularizedGamma_sub ha c).neg.continuousOn
    (fun y hy => (hasDerivAt_regularizedGamma_sub ha hc hy).fun_neg)
    (by simp [Real.zero_rpow ha.ne'])
    (by simpa only [neg_zero] using (tendsto_regularizedGamma_sub ha hc).neg)
    fun y z hy hyz hle => ?_))
  refine neg_lt_zero.2 (mul_pos (alzerFactor_pos ha hc (hy.trans hyz))
    (sub_pos.2 (Real.one_lt_exp_iff.2 (h y z hy hyz ?_))))
  by_contra! hneg
  have := mul_neg_of_pos_of_neg (alzerFactor_pos ha hc hy) (sub_neg.2 (Real.exp_lt_one_iff.2 hneg))
  linarith

/-- For `c = Γ(1 + a)^{-1/a}` the constant in `alzerLog` vanishes, and `alzerLog a c y / (c y)` is
`a - 1` times the strictly decreasing `log (u/(1 - e^{-u}))/u` at `u = c y`, plus a constant. -/
private theorem alzerLog_eq (ha : 0 < a) (hc : c = Real.Gamma (1 + a) ^ (-1 / a)) (hy : 0 < y) :
    alzerLog a c y = c * y * ((a - 1) *
      (Real.log (c * y / (1 - Real.exp (-(c * y)))) / (c * y)) + (c - 1) / c) := by
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + a)
  have hc0 : 0 < c := hc ▸ Real.rpow_pos_of_pos hG _
  have h : a * Real.log c + Real.log (Real.Gamma (a + 1)) = 0 := by
    rw [hc, Real.log_rpow hG, add_comm a 1]
    field_simp
    ring
  rw [alzerLog, h]
  field_simp
  ring

/-- **Alzer's inequalities, DLMF 8.10.11–8.10.12, for `0 < a < 1`**: for `0 < x`,
`(1 - e^{-x})^a < P(a, x) < (1 - e^{-dx})^a` with `d = Γ(1 + a)^{-1/a}`. At `a = 1` the three
terms are equal. -/
theorem regularizedGamma_mem_Ioo_of_lt_one (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x) :
    regularizedGamma a x ∈ Ioo ((1 - Real.exp (-x)) ^ a)
      ((1 - Real.exp (-(Real.Gamma (1 + a) ^ (-1 / a) * x))) ^ a) := by
  constructor
  · have key := one_sub_exp_neg_rpow_lt_regularizedGamma (c := 1) ha one_pos
      (fun _ _ _ hyz h => ?_) hx
    · simpa only [one_mul] using key
    have := Real.strictMono_log_div_one_sub_exp_neg hyz
    simp only [alzerLog, one_mul, sub_self, zero_mul, add_zero] at h ⊢
    nlinarith
  · have hc : 0 < Real.Gamma (1 + a) ^ (-1 / a) :=
      Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _
    refine regularizedGamma_lt_one_sub_exp_neg_rpow ha hc (fun y z hy hyz h => ?_) hx
    have hz := hy.trans hyz
    rw [alzerLog_eq ha rfl hy] at h
    rw [alzerLog_eq ha rfl hz]
    have h1 := Real.strictAntiOn_log_div_one_sub_exp_neg_div (mul_pos hc hy).ne' (mul_pos hc hz).ne'
      (mul_lt_mul_of_pos_left hyz hc)
    have h2 := nonneg_of_mul_nonneg_right h (mul_pos hc hy)
    have h3 := mul_lt_mul_of_neg_left h1 (sub_neg.2 ha1)
    exact mul_pos (mul_pos hc hz) (by linarith)

/-- **Alzer's inequalities, DLMF 8.10.11–8.10.12, for `1 < a`**: for `0 < x`,
`(1 - e^{-dx})^a < P(a, x) < (1 - e^{-x})^a` with `d = Γ(1 + a)^{-1/a}`. -/
theorem regularizedGamma_mem_Ioo_of_one_lt (ha : 1 < a) (hx : 0 < x) :
    regularizedGamma a x ∈ Ioo ((1 - Real.exp (-(Real.Gamma (1 + a) ^ (-1 / a) * x))) ^ a)
      ((1 - Real.exp (-x)) ^ a) := by
  have ha0 : 0 < a := one_pos.trans ha
  constructor
  · have hc : 0 < Real.Gamma (1 + a) ^ (-1 / a) :=
      Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _
    refine one_sub_exp_neg_rpow_lt_regularizedGamma ha0 hc (fun y z hy hyz h => ?_) hx
    have hz := hy.trans hyz
    rw [alzerLog_eq ha0 rfl hy] at h
    rw [alzerLog_eq ha0 rfl hz]
    have h1 := Real.strictAntiOn_log_div_one_sub_exp_neg_div (mul_pos hc hy).ne' (mul_pos hc hz).ne'
      (mul_lt_mul_of_pos_left hyz hc)
    have h2 := nonpos_of_mul_nonpos_right h (mul_pos hc hy)
    have h3 := mul_lt_mul_of_pos_left h1 (sub_pos.2 ha)
    exact mul_neg_of_pos_of_neg (mul_pos hc hz) (by linarith)
  · have key := regularizedGamma_lt_one_sub_exp_neg_rpow (c := 1) ha0 one_pos
      (fun _ _ _ hyz h => ?_) hx
    · simpa only [one_mul] using key
    have := Real.strictMono_log_div_one_sub_exp_neg hyz
    simp only [alzerLog, one_mul, sub_self, zero_mul, add_zero] at h ⊢
    nlinarith

end TauCeti

namespace Complex

/-! ### The median -/

/-- **DLMF 8.10.13, left inequality**: `Γ(a, a)/Γ(a) < 1/2` for every real `a > 0`. -/
theorem upperIncompleteGamma_self_ofReal_re_div_Gamma_lt_half (ha : 0 < a) :
    (upperIncompleteGamma a a).re / Real.Gamma a < 1 / 2 := by
  -- `γ(a, a²/t) - Γ(a, t)` decreases to `0` on `[a, ∞)`.
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt
      (fun t : ℝ => TauCeti.lowerIncompleteGamma a (a ^ 2 / t) - (upperIncompleteGamma a t).re)
      (t⁻¹ * (t ^ a * Real.exp (-t) - (a ^ 2 / t) ^ a * Real.exp (-(a ^ 2 / t)))) t := by
    have hs : 0 < a ^ 2 / t := by positivity
    refine (((TauCeti.hasDerivAt_lowerIncompleteGamma ha hs).comp t
      ((hasDerivAt_const t (a ^ 2)).fun_div (hasDerivAt_id' t) ht.ne')).fun_sub
        (hasDerivAt_upperIncompleteGamma_ofReal_re a ht)).congr_deriv ?_
    rw [Real.rpow_sub_one hs.ne', Real.rpow_sub_one ht.ne']
    field_simp
    ring
  have h := TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_neg (x := a)
    (fun t ht => (hd (ha.trans_le ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd (ha.trans ht)) (L := 0) ?_ fun t ht => ?_
  · have h2 := upperIncompleteGamma_ofReal_re_eq_sub ha ha.le
    rw [show a ^ 2 / a = a by field_simp] at h
    rw [div_lt_iff₀ (Real.Gamma_pos_of_pos ha)]
    linarith
  · have h1 : Tendsto (fun t : ℝ => TauCeti.lowerIncompleteGamma a (a ^ 2 / t)) atTop (𝓝 0) := by
      have := ((TauCeti.continuous_lowerIncompleteGamma a).tendsto 0).comp
        ((tendsto_const_nhds (x := a ^ 2)).div_atTop tendsto_id)
      simpa [Function.comp_def] using this
    simpa using h1.sub (tendsto_upperIncompleteGamma_ofReal_re_atTop a)
  · have ht0 := ha.trans ht
    have hs : 0 < a ^ 2 / t := by positivity
    refine mul_neg_of_pos_of_neg (inv_pos.2 ht0) (sub_neg.2 ?_)
    rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hs, ← Real.exp_add, ← Real.exp_add,
      Real.exp_lt_exp, Real.log_div (by positivity) ht0.ne', Real.log_pow]
    -- `u < sinh u` at `u = log (t/a)`
    have h1 := Real.self_lt_sinh_iff.2 (Real.log_pos ((one_lt_div ha).2 ht))
    rw [Real.sinh_log (by positivity), Real.log_div ht0.ne' ha.ne', inv_div] at h1
    have h2 := mul_lt_mul_of_pos_left h1 ha
    have h3 : a * (t / a - a / t) = t - a ^ 2 / t := by field_simp
    push_cast
    linarith

/-- **DLMF 8.10.13, right inequality**: `1/2 < Γ(a, a - 1)/Γ(a)` for every real `a ≥ 1`. -/
theorem half_lt_upperIncompleteGamma_sub_one_ofReal_re_div_Gamma (ha : 1 ≤ a) :
    1 / 2 < (upperIncompleteGamma a (a - 1 : ℝ)).re / Real.Gamma a := by
  rcases ha.eq_or_lt with rfl | ha
  · norm_num
  have ha0 : 0 < a := one_pos.trans ha
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by ring⟩
  have hm : 0 < m := by linarith
  rw [add_sub_cancel_right]
  -- `γ(a, m - s) - Γ(a, m + s)` increases with `s ∈ [0, m]`, where `m = a - 1`.
  have hd {s : ℝ} (hs0 : 0 ≤ s) (hs : s < m) : HasDerivAt
      (fun s : ℝ => TauCeti.lowerIncompleteGamma (m + 1) (m - s) -
        (upperIncompleteGamma (m + 1 : ℝ) (m + s : ℝ)).re)
      ((m + s) ^ m * Real.exp (-(m + s)) - (m - s) ^ m * Real.exp (-(m - s))) s := by
    refine (((TauCeti.hasDerivAt_lowerIncompleteGamma ha0 (sub_pos.2 hs)).comp s
      ((hasDerivAt_id' s).const_sub m)).fun_sub
        ((hasDerivAt_upperIncompleteGamma_ofReal_re (m + 1) (by linarith : 0 < m + s)).comp s
          ((hasDerivAt_id' s).const_add m))).congr_deriv ?_
    rw [add_sub_cancel_right]
    ring
  have h := TauCeti.lt_of_hasDerivAt_pos hm (fun s hs => ?_) (fun s hs => hd hs.1.le hs.2)
    fun s hs => ?_
  · have h2 := upperIncompleteGamma_ofReal_re_eq_sub ha0 hm.le
    have h3 := upperIncompleteGamma_ofReal_re_pos (m + 1) (by linarith : 0 < m + m)
    simp only [sub_zero, add_zero, sub_self,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl] at h
    rw [lt_div_iff₀ (Real.Gamma_pos_of_pos ha0)]
    linarith
  · refine ContinuousWithinAt.sub ?_ ?_
    · exact ((TauCeti.continuous_lowerIncompleteGamma (m + 1)).comp
        (continuous_const.sub continuous_id)).continuousWithinAt
    · exact ((hasDerivAt_upperIncompleteGamma_ofReal_re (m + 1)
        (by linarith [hs.1] : 0 < m + s)).continuousAt.comp
          (f := fun s => m + s) (by fun_prop)).continuousWithinAt
  · obtain ⟨hs0, hs⟩ := hs
    have h1 : 0 < m + s := by linarith
    have h2 : 0 < m - s := by linarith
    rw [sub_pos, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_add, ← Real.exp_add,
      Real.exp_lt_exp]
    -- `s/m < artanh (s/m) = log ((m + s)/(m - s))/2`
    have h3 := Real.self_lt_artanh (div_pos hs0 hm) ((div_lt_one hm).2 hs)
    rw [Real.artanh_eq_half_log ⟨by linarith [div_pos hs0 hm], ((div_lt_one hm).2 hs).le⟩] at h3
    have h4 : (1 + s / m) / (1 - s / m) = (m + s) / (m - s) := by
      have := sub_pos.2 ((div_lt_one hm).2 hs)
      field_simp
    rw [h4, Real.log_div h1.ne' h2.ne'] at h3
    have h5 := mul_lt_mul_of_pos_left h3 hm
    rw [mul_div_cancel₀ _ hm.ne'] at h5
    linarith

end Complex
