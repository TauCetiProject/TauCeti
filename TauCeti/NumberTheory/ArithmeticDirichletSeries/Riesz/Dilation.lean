/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic

/-!
# A dilation of the first Riesz sum

Compare `S(xr) - r S(x)` with the two ordinary partial sums multiplied
by `r - 1`. The inequalities have the same orientation on either side
of `r = 1`. Only real parts of coefficients between the two endpoints
need to be nonnegative.
-/

public section

open Finset

namespace TauCeti

private theorem riesz_ramp_le {x r a : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (ha : min ⌊x⌋₊ ⌊x * r⌋₊ < n → 0 ≤ a) :
    (r - 1) * (if n ≤ ⌊x⌋₊ then a else 0) ≤
      a * max (x * r / n - 1) 0 - r * (a * max (x / n - 1) 0) ∧
    a * max (x * r / n - 1) 0 - r * (a * max (x / n - 1) 0) ≤
      (r - 1) * (if n ≤ ⌊x * r⌋₊ then a else 0) := by
  have he (t : ℝ) : n ≤ ⌊t⌋₊ ↔ 1 ≤ t / n := by
    rw [Nat.le_floor_iff' hn.ne', one_le_div (Nat.cast_pos.mpr hn)]
  rcases le_or_gt n (min ⌊x⌋₊ ⌊x * r⌋₊) with h | h
  · obtain ⟨hx, hy⟩ := le_min_iff.mp h
    rw [ite_eq_left hx, ite_eq_left hy, max_eq_left (sub_nonneg.mpr ((he _).mp hx)),
      max_eq_left (sub_nonneg.mpr ((he _).mp hy)), ← div_mul_eq_mul_div]
    constructor <;> linarith
  have h₀ := ha h
  simp only [he, ← div_mul_eq_mul_div]
  constructor
  · split_ifs with hx
    · rw [max_eq_left (sub_nonneg.mpr hx)]
      linarith only [mul_le_mul_of_nonneg_left (le_max_left (x / n * r - 1) 0) h₀]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hx)), mul_zero, mul_zero, mul_zero, sub_zero]
      exact mul_nonneg h₀ (le_max_right ..)
  · split_ifs with hy
    · rw [max_eq_left (sub_nonneg.mpr hy)]
      linarith only [mul_le_mul_of_nonneg_left (le_max_left (x / n - 1) 0) (mul_nonneg hr h₀)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hy)), mul_zero, mul_zero]
      exact sub_nonpos.mpr (mul_nonneg hr (mul_nonneg h₀ (le_max_right ..)))

private theorem rieszSum_re_eq_sum (a : ℕ → ℂ) {x : ℝ} {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    (rieszSum a x).re = ∑ n ∈ Icc 1 N, (a n).re * max (x / n - 1) 0 := by
  rw [rieszSum_eq_sum_max_of_floor_le _ hN]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- The change of the Riesz sum under any nonnegative dilation is between
the scaled partial sums at the endpoints. The sign condition is local. -/
theorem rieszSum_dilate_mem_Icc (a : ℕ → ℂ) {x r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ n ∈ Ioc (min ⌊x⌋₊ ⌊x * r⌋₊) (max ⌊x⌋₊ ⌊x * r⌋₊), 0 ≤ (a n).re) :
    (rieszSum a (x * r) - (r : ℂ) * rieszSum a x).re ∈
      Set.Icc ((r - 1) * ∑ n ∈ Ioc 0 ⌊x⌋₊, (a n).re)
        ((r - 1) * ∑ n ∈ Ioc 0 ⌊x * r⌋₊, (a n).re) := by
  let N := max ⌊x⌋₊ ⌊x * r⌋₊
  have hf (m : ℕ) (hm : m ≤ N) : (Icc 1 N).filter (fun n ↦ n ≤ m) = Ioc 0 m := by
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [Set.mem_Icc, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, rieszSum_re_eq_sum _ (le_max_right ⌊x⌋₊ _),
    rieszSum_re_eq_sum _ (le_max_left _ ⌊x * r⌋₊), ← hf _ (le_max_left ..),
    ← hf _ (le_max_right ..), sum_filter, sum_filter, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib]
  constructor
  · exact sum_le_sum fun n hn ↦ (riesz_ramp_le (x := x) hr (mem_Icc.mp hn).1
      fun h ↦ ha n (mem_Ioc.mpr ⟨h, (mem_Icc.mp hn).2⟩)).1
  · exact sum_le_sum fun n hn ↦ (riesz_ramp_le (x := x) hr (mem_Icc.mp hn).1
      fun h ↦ ha n (mem_Ioc.mpr ⟨h, (mem_Icc.mp hn).2⟩)).2

end TauCeti
