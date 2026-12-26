/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Data.Nat.Choose.Central

/-!
# A transition function with explicit derivative bounds

For `a < b` and `k : ℕ` there is a `C^(k+1)` function that is `0` on `(-∞, a]` and `1` on `[b, ∞)`,
with explicit bounds on `(a, b)` for its derivatives of all positive orders. It is the integral from
`a` to `x` of the `(k+1)`-st power of the positive part of `(y - a) (b - y)`, divided by the
integral from `a` to `b`. Cauchy's estimate bounds the derivatives of the integrand.

## Main results

* `LT.lt.abs_iteratedDeriv_sub_mul_sub_pow_le`: derivatives of `((y - a) (b - y))^n` on `[a, b]`.
* `Nat.exists_contDiff_transition`: the transition function.
-/

public section

open MeasureTheory Set
open scoped Nat Topology

namespace TauCeti

/-- For `a < b` and `x ∈ [a, b]`, the `m`-th derivative of `((y - a) (b - y))^n` at `y = x` is at
most `m! (3/8 (b - a)^2)^n (4 / (b - a))^m` in absolute value. -/
theorem _root_.LT.lt.abs_iteratedDeriv_sub_mul_sub_pow_le {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (n m : ℕ) :
    |iteratedDeriv m (fun y ↦ ((y - a) * (b - y)) ^ n) x| ≤
      m ! * (3 / 8 * (b - a) ^ 2) ^ n * (4 / (b - a)) ^ m := by
  have := sub_pos.2 hab
  have hd : Differentiable ℂ fun z : ℂ ↦ ((z - a) * (b - z)) ^ n := by fun_prop
  have hre := hd.differentiableOn.iteratedDeriv_ofReal
    (g := fun y ↦ ((y - a) * (b - y)) ^ n) isOpen_univ isOpen_univ (mapsTo_univ _ _)
    (fun y _ ↦ by simp) m (mem_univ x)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hre]
  -- Cauchy's estimate on the circle of radius `(b - a) / 4` about `x`.
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by positivity)
    hd.diffContOnCl (R := (b - a) / 4) (C := (3 / 8 * (b - a) ^ 2) ^ n) fun z hz ↦ ?_).trans_eq ?_
  · rw [norm_pow]; gcongr
    have hz' : ‖z - x‖ = (b - a) / 4 := mem_sphere_iff_norm.1 hz
    have hprod : 0 ≤ (x - a) * (b - x) := mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)
    calc
      _ = ‖(((x - a) * (b - x) : ℝ) : ℂ) + ((a + b - 2 * x : ℝ) * (z - x) - (z - x) ^ 2)‖ := by
          refine congrArg norm ?_; push_cast; ring
      _ ≤ (x - a) * (b - x) + (|a + b - 2 * x| * ((b - a) / 4) + ((b - a) / 4) ^ 2) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans_eq ?_))
          · rw [Complex.norm_real, Real.norm_of_nonneg hprod]
          · rw [norm_mul, norm_pow, hz', Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 / 8 * (b - a) ^ 2 := by
          nlinarith [sq_nonneg (|a + b - 2 * x| - (b - a) / 2), sq_abs (a + b - 2 * x)]
  · rw [div_eq_mul_inv, ← inv_pow, inv_div]

/-- For `a < b` there is a `C^(k+1)` function equal to `0` on `(-∞, a]` and to `1` on `[b, ∞)`
whose `(m+1)`-st derivative, for every `m`, is at most
`(2k+3) (3/2)^(k+1) / 8 * m! * (4 / (b - a))^(m+1)` in absolute value on `(a, b)`. -/
theorem _root_.Nat.exists_contDiff_transition (k : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (k + 1) G ∧ (∀ x ≤ a, G x = 0) ∧ (∀ x, b ≤ x → G x = 1) ∧
      ∀ m, ∀ x ∈ Ioo a b, |iteratedDeriv (m + 1) G x| ≤
        (2 * k + 3) * (3 / 2) ^ (k + 1) / 8 * m ! * (4 / (b - a)) ^ (m + 1) := by
  have := sub_pos.2 hab
  set w : ℝ → ℝ := fun x ↦ max ((x - a) * (b - x)) 0 ^ (k + 1)
  have hw : ContDiff ℝ k w := by simpa only [w, Function.comp_def] using
    (contDiff_max_zero_pow k.lt_succ_self).comp (f := fun x ↦ (x - a) * (b - x)) (by fun_prop)
  have hz {c d : ℝ} (h : ∀ y ∈ uIoc c d, y ≤ a ∨ b ≤ y) : ∫ y in c..d, w y = 0 := by
    refine intervalIntegral.integral_zero_ae (.of_forall fun y hy ↦ ?_)
    have : (y - a) * (b - y) ≤ 0 := by simpa only [← neg_sub y b, mul_neg, neg_nonpos] using
      (sub_mul_sub_nonneg_iff y hab.le).2 (h y hy)
    simp [w, this]
  have hint (c d : ℝ) : IntervalIntegrable w volume c d := hw.continuous.intervalIntegrable c d
  have hw1 {x : ℝ} (hx : x ∈ Icc a b) : w x = ((x - a) * (b - x)) ^ (k + 1) := by
    simp only [w, max_eq_left (mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2))]
  set I := ∫ x in a..b, w x
  have hI : I = (k + 1)! * (k + 1)! / (2 * (k + 1) + 1)! * (b - a) ^ (2 * (k + 1) + 1) := by
    rw [two_mul (k + 1), ← (k + 1).integral_Ioo_sub_pow_mul_sub_pow (k + 1) hab.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_congr fun x hx ↦
      (hw1 (uIcc_of_le hab.le ▸ hx)).trans (mul_pow _ _ _)
  have hI0 : 0 < I := by rw [hI]; positivity
  have hIinv : I⁻¹ ≤ (2 * k + 3) * (2 * 4 ^ k) / (b - a) ^ (2 * (k + 1) + 1) := by
    rw [hI, mul_inv, inv_div, ← div_eq_mul_inv]
    gcongr
    exact (div_le_iff₀ (by positivity)).2 (mod_cast Nat.factorial_two_mul_add_three_le k)
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ I⁻¹ * ∫ y in a..x, w y) (I⁻¹ * w x) x :=
    (hw.continuous.integral_hasStrictDerivAt a x).hasDerivAt.const_mul I⁻¹
  have hd := deriv_eq hderiv
  refine ⟨fun x ↦ I⁻¹ * ∫ y in a..x, w y, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun m x hx ↦ ?_⟩
  · refine contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hderiv x).differentiableAt, by simp, ?_⟩
    simpa only [hd] using contDiff_const.mul hw
  · simp only [hz fun y hy ↦ .inl (uIoc_of_ge hx ▸ hy : y ∈ Ioc x a).2, mul_zero]
  · simp only [← intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b x),
      hz fun y hy ↦ .inr (uIoc_of_le hx ▸ hy : y ∈ Ioc b x).1.le, add_zero]
    exact inv_mul_cancel₀ hI0.ne'
  · have hev : w =ᶠ[𝓝 x] fun y ↦ ((y - a) * (b - y)) ^ (k + 1) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hw1 (Ioo_subset_Icc_self hy)
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, hev.iteratedDeriv_eq, abs_mul,
      abs_of_pos (inv_pos.2 hI0)]
    refine (mul_le_mul hIinv (hab.abs_iteratedDeriv_sub_mul_sub_pow_le (Ioo_subset_Icc_self hx)
      (k + 1) m) (abs_nonneg _) (by positivity)).trans_eq ?_
    have h4 : (3 / 2 : ℝ) ^ (k + 1) = 4 * 4 ^ k * (3 / 8) ^ (k + 1) := by
      rw [← pow_succ', ← mul_pow]; norm_num
    rw [h4, mul_pow _ ((b - a) ^ 2), pow_succ (4 / (b - a)) m, ← pow_mul]
    field_simp
    ring

end TauCeti
