/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower

/-!
# Inequalities for the lower incomplete Gamma function

This file proves DLMF 8.10.2, which bounds `γ(a, x)`, and 8.10.7–8.10.8, which bound the integral
`I = ∫₀ˣ t^{a-1} e^t dt = Γ(a) x^a γ*(a, -x)`, the lower incomplete Gamma function at a negative
argument. Here `γ*` is Tricomi's entire function `Complex.tricomiIncompleteGamma`.

The bounds for `γ(a, x)` are stated for the real function `TauCeti.lowerIncompleteGamma`, which
agrees with `Complex.lowerIncompleteGamma` by `Complex.lowerIncompleteGamma_ofReal`. The bounds for
the integral are stated twice: for `0 < a` through the integral, as in DLMF, and for `0 ≤ a` through
`γ*`, which includes the limiting case `a = 0`.

Each bound is proved by differentiating the difference of its two sides, which vanishes at `x = 0`
after multiplication by a power of `x`.

## Main results

* `TauCeti.rpow_div_mul_one_sub_exp_neg_le_lowerIncompleteGamma` and
  `TauCeti.lowerIncompleteGamma_le_rpow_div_mul_one_sub_exp_neg`: DLMF 8.10.2 for `0 < a ≤ 1`, and
  its reverse for `1 ≤ a`;
* `Complex.intervalIntegral_cpow_mul_exp` and `Complex.intervalIntegral_rpow_mul_exp`: DLMF 8.10.7,
  for complex and for real `a`;
* `Complex.mul_rpow_neg_mul_exp_neg_mul_intervalIntegral_mem_Ioo`: DLMF 8.10.8 for `0 < a`;
* `Complex.Gamma_mul_exp_neg_mul_tricomiIncompleteGamma_neg_ofReal_re_mem_Ioo`: DLMF 8.10.8 for
  `0 ≤ a`, through `γ*`;
* `Complex.tendsto_mul_rpow_neg_mul_exp_neg_mul_intervalIntegral`: the middle term of 8.10.8 tends
  to `e^{-x}` as `a → 0+`.

## References

* [NIST Digital Library of Mathematical Functions, §8.10](https://dlmf.nist.gov/8.10)
-/

public section

open Filter Set
open scoped Topology

variable {a x y : ℝ}

namespace TauCeti

/-! ### Bounds for `γ(a, x)` -/

/-- The derivative of `a γ(a, y) - y^{a-1} (1 - e^{-y})`. -/
private theorem hasDerivAt_mul_lowerIncompleteGamma_sub (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun y => a * lowerIncompleteGamma a y - y ^ (a - 1) * (1 - Real.exp (-y)))
      ((1 - a) * y ^ (a - 1 - 1) * (1 - (y + 1) * Real.exp (-y))) y := by
  refine (((hasDerivAt_lowerIncompleteGamma ha hy).const_mul a).fun_sub
    ((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hy.ne')).fun_mul
      ((hasDerivAt_neg y).exp.const_sub 1))).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne' (a - 1)]
  field_simp
  ring

private theorem continuousOn_mul_lowerIncompleteGamma_sub (ha : 0 < a) :
    ContinuousOn (fun y => a * lowerIncompleteGamma a y - y ^ (a - 1) * (1 - Real.exp (-y)))
      (Ici 0) := by
  intro y hy
  rcases (mem_Ici.1 hy).eq_or_lt with rfl | hy
  swap
  · exact (hasDerivAt_mul_lowerIncompleteGamma_sub ha hy).continuousAt.continuousWithinAt
  -- `0 ≤ y^{a-1} (1 - e^{-y}) ≤ y^a`
  refine ((continuous_lowerIncompleteGamma a).const_mul a).continuousWithinAt.sub ?_
  have h : Tendsto (fun y : ℝ => y ^ a) (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).continuousWithinAt.tendsto (s := Ici 0)
  rw [ContinuousWithinAt, neg_zero, Real.exp_zero, sub_self, mul_zero]
  refine squeeze_zero' ?_ ?_ h <;> filter_upwards [self_mem_nhdsWithin] with y hy <;>
    rw [mem_Ici] at hy
  · exact mul_nonneg (Real.rpow_nonneg hy _)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hy)))
  · rcases hy.eq_or_lt with rfl | hy
    · simp [Real.rpow_nonneg]
    · calc _ ≤ y ^ (a - 1) * y := by gcongr; linarith [Real.one_sub_le_exp_neg y]
        _ = y ^ a := by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]

private theorem add_one_mul_exp_neg_le_one (y : ℝ) : (y + 1) * Real.exp (-y) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos y)]
  exact Real.add_one_le_exp y

/-- **DLMF 8.10.2**: for `0 < a ≤ 1` and `0 ≤ x`, `(x^{a-1}/a) (1 - e^{-x}) ≤ γ(a, x)`. -/
theorem rpow_div_mul_one_sub_exp_neg_le_lowerIncompleteGamma (ha : 0 < a) (ha1 : a ≤ 1)
    (hx : 0 ≤ x) : x ^ (a - 1) / a * (1 - Real.exp (-x)) ≤ lowerIncompleteGamma a x := by
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (continuousOn_mul_lowerIncompleteGamma_sub ha)
    (fun y hy => (hasDerivAt_mul_lowerIncompleteGamma_sub ha (by simpa using hy)).hasDerivWithinAt)
    (fun y hy => by
      have hy : 0 < y := by simpa using hy
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 ha1) (Real.rpow_nonneg hy.le _))
        (sub_nonneg.2 (add_one_mul_exp_neg_le_one y))) self_mem_Ici hx hx
  simp only [lowerIncompleteGamma_eq_zero_of_nonpos_right a le_rfl, neg_zero, Real.exp_zero,
    sub_self, mul_zero, sub_nonneg] at h
  rwa [div_mul_eq_mul_div, div_le_iff₀' ha]

/-- **The reverse of DLMF 8.10.2**: for `1 ≤ a` and `0 ≤ x`, `γ(a, x) ≤ (x^{a-1}/a) (1 - e^{-x})`.
-/
theorem lowerIncompleteGamma_le_rpow_div_mul_one_sub_exp_neg (ha : 1 ≤ a) (hx : 0 ≤ x) :
    lowerIncompleteGamma a x ≤ x ^ (a - 1) / a * (1 - Real.exp (-x)) := by
  have ha0 : 0 < a := by linarith
  have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (continuousOn_mul_lowerIncompleteGamma_sub ha0)
    (fun y hy => (hasDerivAt_mul_lowerIncompleteGamma_sub ha0 (by simpa using hy)).hasDerivWithinAt)
    (fun y hy => by
      have hy : 0 < y := by simpa using hy
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ha) (Real.rpow_nonneg hy.le _))
        (sub_nonneg.2 (add_one_mul_exp_neg_le_one y))) self_mem_Ici hx hx
  simp only [lowerIncompleteGamma_eq_zero_of_nonpos_right a le_rfl, neg_zero, Real.exp_zero,
    sub_self, mul_zero, sub_nonpos] at h
  rwa [div_mul_eq_mul_div, le_div_iff₀' ha0]

end TauCeti

namespace Complex

/-! ### Bounds for `∫₀ˣ t^{a-1} e^t dt` -/

/-- **DLMF 8.10.7**: `∫₀ˣ t^{a-1} e^t dt = Γ(a) x^a γ*(a, -x)` for `0 < Re a` and `0 ≤ x`. -/
theorem intervalIntegral_cpow_mul_exp {a : ℂ} (ha : 0 < a.re) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (a - 1) * cexp t =
      Gamma a * (x : ℂ) ^ a * tricomiIncompleteGamma a (-x) := by
  have h := TauCeti.intervalIntegral_cpow_mul_exp_neg_mul ha (neg_ne_zero.2 one_ne_zero) hx
  simp only [neg_one_mul, neg_neg] at h
  rw [h, lowerIncompleteGamma_def, regularizedGamma_def, ← mul_neg_one (x : ℂ),
    ofReal_mul_cpow hx, cpow_neg]
  have : (-1 : ℂ) ^ a ≠ 0 := by simp
  field_simp

/-- The real form of DLMF 8.10.7: `∫₀ˣ t^{a-1} e^t dt = Γ(a) x^a γ*(a, -x)` for `0 < a` and
`0 ≤ x`. -/
theorem intervalIntegral_rpow_mul_exp (ha : 0 < a) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp t =
      Real.Gamma a * x ^ a * (tricomiIncompleteGamma a (-x)).re := by
  have h := intervalIntegral_cpow_mul_exp (a := a) (by simpa using ha) hx
  rw [Gamma_ofReal, ← ofReal_cpow hx, ← ofReal_mul] at h
  rw [← re_ofReal_mul, ← h, ← ofReal_re (∫ t in (0 : ℝ)..x, _), ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx] at ht
  simp [ofReal_cpow ht.1]

/-- The derivative of `y^a (Γ(a + 1) γ*(a, -y) - e^y R(y))`. -/
private theorem hasDerivAt_rpow_mul_tricomiIncompleteGamma_sub (ha : 0 ≤ a) (hy : 0 < y)
    {R : ℝ → ℝ} {R' : ℝ} (hR : HasDerivAt R R' y) :
    HasDerivAt (fun y : ℝ => y ^ a *
        (Real.Gamma (a + 1) * (tricomiIncompleteGamma a (-y)).re - Real.exp y * R y))
      (y ^ (a - 1) * Real.exp y * (a - (a + y) * R y - y * R')) y := by
  have hG : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hT : HasDerivAt (fun y : ℝ => (tricomiIncompleteGamma a (-y)).re)
      (a * (tricomiIncompleteGamma (a + 1) (-y)).re) y := by
    have h := ((hasDerivAt_tricomiIncompleteGamma a (-y)).comp (y : ℂ)
      (hasDerivAt_neg (y : ℂ))).real_of_complex
    simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg, re_ofReal_mul] using h
  -- `γ*(a, -y) = -y γ*(a + 1, -y) + e^y / Γ(a + 1)`
  have hrec := congrArg re (tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a (-y))
  rw [neg_neg, add_re, ← ofReal_neg, re_ofReal_mul, ← ofReal_exp, ← ofReal_one, ← ofReal_add,
    Gamma_ofReal, ← ofReal_div, ofReal_re, ofReal_neg, ofReal_add, ofReal_one] at hrec
  refine ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hy.ne')).fun_mul
    ((hT.const_mul _).fun_sub ((Real.hasDerivAt_exp y).fun_mul hR))).congr_deriv ?_
  rw [hrec, show y ^ a = y ^ (a - 1) * y by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]]
  field_simp
  ring

private theorem continuousOn_rpow_mul_tricomiIncompleteGamma_sub (ha : 0 ≤ a) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc 0 x)) :
    ContinuousOn (fun y : ℝ => y ^ a *
      (Real.Gamma (a + 1) * (tricomiIncompleteGamma a (-y)).re - Real.exp y * R y)) (Icc 0 x) := by
  have h1 : Continuous fun y : ℝ => y ^ a := continuous_id.rpow_const fun _ => Or.inr ha
  have h2 : Continuous fun y : ℝ => (tricomiIncompleteGamma a (-y)).re :=
    continuous_re.comp ((differentiable_tricomiIncompleteGamma a).continuous.comp
      continuous_ofReal.neg)
  exact h1.continuousOn.mul
    ((h2.const_mul _).continuousOn.sub (Real.continuous_exp.continuousOn.mul hR))

/-- `Γ(a + 1) γ*(a, 0) = 1`. -/
private theorem Gamma_mul_tricomiIncompleteGamma_neg_zero (ha : 0 ≤ a) :
    Real.Gamma (a + 1) * (tricomiIncompleteGamma a (-(0 : ℝ))).re = 1 := by
  rw [ofReal_zero, neg_zero, tricomiIncompleteGamma_zero_right, ← ofReal_one, ← ofReal_add,
    Gamma_ofReal, ← ofReal_inv, ofReal_re,
    mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- The left inequality in DLMF 8.10.8, multiplied by `e^x`. -/
private theorem exp_mul_lt_Gamma_mul_tricomiIncompleteGamma_neg (ha : 0 ≤ a) (hx : 0 < x) :
    Real.exp x * (((a + 1) * (a + 2) - x) / ((a + 1) * (a + 2 + x))) <
      Real.Gamma (a + 1) * (tricomiIncompleteGamma a (-x)).re := by
  have hd {y : ℝ} (hy : 0 ≤ y) :
      HasDerivAt (fun y => ((a + 1) * (a + 2) - y) / ((a + 1) * (a + 2 + y)))
        (-(a + 2) ^ 2 / ((a + 1) * (a + 2 + y) ^ 2)) y := by
    refine (((hasDerivAt_id' y).const_sub _).fun_div (((hasDerivAt_id' y).const_add (a + 2))
      |>.const_mul (a + 1)) (by positivity)).congr_deriv ?_
    field_simp
    ring
  have h := TauCeti.lt_of_hasDerivAt_pos hx (continuousOn_rpow_mul_tricomiIncompleteGamma_sub ha
      fun y hy => (hd hy.1).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_rpow_mul_tricomiIncompleteGamma_sub ha hy.1 (hd hy.1.le))
    fun y hy => by
      have hy := hy.1
      refine mul_pos (by positivity) ?_
      suffices h : a - (a + y) * (((a + 1) * (a + 2) - y) / ((a + 1) * (a + 2 + y))) -
          y * (-(a + 2) ^ 2 / ((a + 1) * (a + 2 + y) ^ 2)) =
          y ^ 3 / ((a + 1) * (a + 2 + y) ^ 2) by rw [h]; positivity
      field_simp
      ring
  rw [Gamma_mul_tricomiIncompleteGamma_neg_zero ha, Real.exp_zero, sub_zero, add_zero,
    div_self (by positivity), mul_one, sub_self, mul_zero] at h
  exact sub_pos.1 (pos_of_mul_pos_right h (Real.rpow_nonneg hx.le a))

/-- The right inequality in DLMF 8.10.8, multiplied by `e^x`. -/
private theorem Gamma_mul_tricomiIncompleteGamma_neg_lt_exp_mul (ha : 0 ≤ a) (hx : 0 < x) :
    Real.Gamma (a + 1) * (tricomiIncompleteGamma a (-x)).re <
      Real.exp x * ((a + 1) / (a + 1 + x)) := by
  have hd {y : ℝ} (hy : 0 ≤ y) : HasDerivAt (fun y => (a + 1) / (a + 1 + y))
      (-(a + 1) / (a + 1 + y) ^ 2) y := by
    refine ((hasDerivAt_const y (a + 1)).fun_div ((hasDerivAt_id' y).const_add (a + 1))
      (by positivity)).congr_deriv ?_
    ring
  have h := TauCeti.lt_of_hasDerivAt_neg hx (continuousOn_rpow_mul_tricomiIncompleteGamma_sub ha
      fun y hy => (hd hy.1).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_rpow_mul_tricomiIncompleteGamma_sub ha hy.1 (hd hy.1.le))
    fun y hy => by
      have hy := hy.1
      refine mul_neg_of_pos_of_neg (by positivity) ?_
      suffices h : a - (a + y) * ((a + 1) / (a + 1 + y)) - y * (-(a + 1) / (a + 1 + y) ^ 2) =
          -(y ^ 2 / (a + 1 + y) ^ 2) by rw [h]; exact neg_lt_zero.2 (by positivity)
      field_simp
      ring
  rw [Gamma_mul_tricomiIncompleteGamma_neg_zero ha, Real.exp_zero, add_zero,
    div_self (by positivity), mul_one, sub_self, mul_zero] at h
  exact sub_neg.1 (neg_of_mul_neg_right h (Real.rpow_nonneg hx.le a))

/-- **DLMF 8.10.8 through `γ*`**: for `0 ≤ a` and `0 < x`, `Γ(a + 1) e^{-x} γ*(a, -x)` lies
strictly between `((a + 1)(a + 2) - x)/((a + 1)(a + 2 + x))` and `(a + 1)/(a + 1 + x)`. For
`0 < a` the middle term is `a x^{-a} e^{-x} ∫₀ˣ t^{a-1} e^t dt`; at `a = 0`, where that integral
diverges, it is `e^{-x}`. -/
theorem Gamma_mul_exp_neg_mul_tricomiIncompleteGamma_neg_ofReal_re_mem_Ioo (ha : 0 ≤ a)
    (hx : 0 < x) :
    Real.Gamma (a + 1) * Real.exp (-x) * (tricomiIncompleteGamma a (-x)).re ∈
      Ioo (((a + 1) * (a + 2) - x) / ((a + 1) * (a + 2 + x))) ((a + 1) / (a + 1 + x)) := by
  rw [mul_right_comm, Real.exp_neg, ← div_eq_mul_inv]
  exact ⟨(lt_div_iff₀' (Real.exp_pos x)).2
      (exp_mul_lt_Gamma_mul_tricomiIncompleteGamma_neg ha hx),
    (div_lt_iff₀' (Real.exp_pos x)).2 (Gamma_mul_tricomiIncompleteGamma_neg_lt_exp_mul ha hx)⟩

/-- For `0 < a` and `0 < x`, the middle term of DLMF 8.10.8 through `γ*`. -/
private theorem mul_rpow_neg_mul_exp_neg_mul_intervalIntegral_eq (ha : 0 < a) (hx : 0 < x) :
    a * x ^ (-a) * Real.exp (-x) * ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp t =
      Real.Gamma (a + 1) * Real.exp (-x) * (tricomiIncompleteGamma a (-x)).re := by
  rw [intervalIntegral_rpow_mul_exp ha hx.le, Real.Gamma_add_one ha.ne', Real.rpow_neg hx.le]
  have := Real.rpow_pos_of_pos hx a
  field_simp

/-- **DLMF 8.10.8**: for `0 < a` and `0 < x`, `a x^{-a} e^{-x} ∫₀ˣ t^{a-1} e^t dt` lies strictly
between `((a + 1)(a + 2) - x)/((a + 1)(a + 2 + x))` and `(a + 1)/(a + 1 + x)`. -/
theorem mul_rpow_neg_mul_exp_neg_mul_intervalIntegral_mem_Ioo (ha : 0 < a) (hx : 0 < x) :
    a * x ^ (-a) * Real.exp (-x) * ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp t ∈
      Ioo (((a + 1) * (a + 2) - x) / ((a + 1) * (a + 2 + x))) ((a + 1) / (a + 1 + x)) := by
  rw [mul_rpow_neg_mul_exp_neg_mul_intervalIntegral_eq ha hx]
  exact Gamma_mul_exp_neg_mul_tricomiIncompleteGamma_neg_ofReal_re_mem_Ioo ha.le hx

/-- For `0 < x`, `a x^{-a} e^{-x} ∫₀ˣ t^{a-1} e^t dt → e^{-x}` as `a → 0+`, the value of the middle
term of DLMF 8.10.8 at `a = 0`. -/
theorem tendsto_mul_rpow_neg_mul_exp_neg_mul_intervalIntegral (hx : 0 < x) :
    Tendsto (fun a : ℝ => a * x ^ (-a) * Real.exp (-x) *
      ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp t) (𝓝[>] 0) (𝓝 (Real.exp (-x))) := by
  have h1 : ContinuousAt (fun a : ℝ => (tricomiIncompleteGamma a (-x)).re) 0 :=
    (continuous_re.comp ((differentiable_tricomiIncompleteGamma_left (-x)).continuous.comp
      continuous_ofReal)).continuousAt
  have h2 : ContinuousAt (fun a : ℝ => Real.Gamma (a + 1)) 0 :=
    ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith).continuousAt (by fun_prop)
  have h := ((h2.mul_const (Real.exp (-x))).mul h1).tendsto
  simp only [Pi.mul_apply, zero_add, Real.Gamma_one, one_mul, ofReal_zero,
    tricomiIncompleteGamma_zero_left, one_re, mul_one] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (mul_rpow_neg_mul_exp_neg_mul_intervalIntegral_eq ha hx).symm

end Complex
