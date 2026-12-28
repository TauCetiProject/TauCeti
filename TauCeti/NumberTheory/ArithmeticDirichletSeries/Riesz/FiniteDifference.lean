/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Complex.Basic

/-!
# Finite differences of first Riesz sums

A forward difference recovers the sum of `a(n)/n` up to the original cutoff, with an error
supported only on the integers between the two cutoffs. This separates the removal of Riesz
smoothing from the analytic estimate for the smoothed sum. If the new coefficients are bounded,
the forward difference quotient recovers the sharp sum with an error per crossed integer.

At a geometric progression of three points, the second difference vanishes for the old
terms. The remaining coefficients lie under a tent of height at most the ratio minus one.
-/

public section

open Finset

namespace TauCeti

/-- In the forward difference of a first Riesz sum, the old terms have slopes `a(n)/n`,
while the new terms retain the ramp at the upper cutoff. -/
theorem rieszSum_sub_eq_mul_sum_div_add_sum_Ioc (a : ℕ → ℂ) {z y : ℝ} (hzy : z ≤ y) :
    rieszSum a y - rieszSum a z =
      ((y - z : ℝ) : ℂ) * (∑ n ∈ Icc 1 ⌊z⌋₊, a n / n) +
        ∑ n ∈ Ioc ⌊z⌋₊ ⌊y⌋₊, a n * ((y : ℂ) / n - 1) := by
  have hI (k : ℕ) : Icc 1 k = Ioc 0 k := by
    rw [← Icc_add_one_left_eq_Ioc, zero_add]
  simp only [rieszSum_def, hI]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le ⌊z⌋₊) (Nat.floor_le_floor hzy),
    add_sub_right_comm, ← sum_sub_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  push_cast
  ring

/-- The error in approximating the first Riesz increment by the old slopes times the cutoff
increment is bounded by the increment times the mass of `‖a(n)‖/n` in the new interval. -/
theorem norm_rieszSum_sub_sub_mul_sum_div_le (a : ℕ → ℂ) {z y : ℝ} (hzy : z ≤ y) :
    ‖rieszSum a y - rieszSum a z - ((y - z : ℝ) : ℂ) * (∑ n ∈ Icc 1 ⌊z⌋₊, a n / n)‖ ≤
      (y - z) * ∑ n ∈ Ioc ⌊z⌋₊ ⌊y⌋₊, ‖a n‖ / n := by
  rw [rieszSum_sub_eq_mul_sum_div_add_sum_Ioc a hzy, add_sub_cancel_left, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
  obtain ⟨hzn, hny⟩ := mem_Ioc.mp hn
  have hn' : 0 < n := (Nat.zero_le _).trans_lt hzn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have h₁ := (Nat.floor_lt' hn'.ne').mp hzn
  have h₂ := (Nat.le_floor_iff' hn'.ne').mp hny
  rw [norm_mul, ← Complex.ofReal_natCast n, ← Complex.ofReal_div,
    Complex.norm_ofReal_sub_one ((one_le_div hn₀).mpr h₂)]
  calc
    _ ≤ ‖a n‖ * ((y - z) / n) := by
      gcongr
      rw [sub_div, sub_le_sub_iff_left]
      exact (div_le_one hn₀).mpr h₁.le
    _ = _ := by ring

/-- A forward difference quotient of a first Riesz sum recovers the inclusive sharp sum up to
an error of at most `M / z` per crossed integer, if those coefficients have norm at most `M`.
No bound is needed on the coefficients at or below the starting cutoff. -/
theorem norm_rieszSum_sub_div_sub_sum_div_le (a : ℕ → ℂ) {z y M : ℝ}
    (hz : 0 < z) (hzy : z < y) (hM : ∀ n ∈ Ioc ⌊z⌋₊ ⌊y⌋₊, ‖a n‖ ≤ M) :
    ‖(rieszSum a y - rieszSum a z) / ((y - z : ℝ) : ℂ) -
        ∑ n ∈ Icc 1 ⌊z⌋₊, a n / n‖ ≤ ((Ioc ⌊z⌋₊ ⌊y⌋₊).card : ℝ) * (M / z) := by
  have hstep : 0 < y - z := sub_pos.mpr hzy
  have hstep₀ : ((y - z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hstep.ne'
  rw [rieszSum_sub_eq_mul_sum_div_add_sum_Ioc a hzy.le, add_div,
    mul_div_cancel_left₀ _ hstep₀, add_sub_cancel_left, sum_div]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn ↦ ?_
  obtain ⟨hnz, hny⟩ := mem_Ioc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hzn : z < n := (Nat.floor_lt' hn0).mp hnz
  have hny' : (n : ℝ) ≤ y := (Nat.le_floor_iff' hn0).mp hny
  have hratio : 0 ≤ y / (n : ℝ) - 1 := sub_nonneg.mpr ((one_le_div (hz.trans hzn)).mpr hny')
  have hcast : (y : ℂ) / n - 1 = ((y / n - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hratio,
    Real.norm_of_nonneg hstep.le]
  calc
    ‖a n‖ * (y / n - 1) / (y - z) ≤ M * (y / n - 1) / (y - z) := by gcongr; exact hM n hn
    _ ≤ M / z := by
      rw [mul_div_assoc, ← mul_one_div M z]
      refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hM n hn))
      calc
        (y / n - 1) / (y - z) = (y - n) / (y - z) / n := by field_simp
        _ ≤ 1 / z := by
          gcongr
          exact (div_le_one hstep).mpr (by linarith)

/-- A second difference at three ordered cutoffs. The left and right steps
have ratio `t`, in the sense that `z - y = t * (y - x)`. No condition on the
coefficients or on the signs of the cutoffs is needed. -/
theorem rieszSum_triangle (a : ℕ → ℂ) {x y z t : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (ht : z - y = t * (y - x)) :
    rieszSum a z - (1 + t : ℂ) * rieszSum a y + (t : ℂ) * rieszSum a x =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, a n * ((t * (n - x) / n : ℝ) : ℂ) +
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, a n * (((z - n) / n : ℝ) : ℂ) := by
  let F (u : ℝ) (n : ℕ) : ℂ := a n * ((u : ℂ) / n - 1)
  have hzx := rieszSum_sub_eq_mul_sum_div_add_sum_Ioc a (hxy.trans hyz)
  have hyx := rieszSum_sub_eq_mul_sum_div_add_sum_Ioc a hxy
  rw [← sum_Ioc_consecutive (F z) (Nat.floor_mono hxy) (Nat.floor_mono hyz)] at hzx
  have hz : z = y + t * (y - x) := by linarith
  have h₁ : ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, F z n - (1 + t : ℂ) * ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, F y n =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, a n * ((t * (n - x) / n : ℝ) : ℂ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hn).1).ne'
    dsimp only [F]
    rw [hz]
    push_cast
    field_simp
    ring
  have h₂ : ∑ n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, F z n =
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, a n * (((z - n) / n : ℝ) : ℂ) := by
    refine sum_congr rfl fun n hn ↦ ?_
    have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hn).1).ne'
    dsimp only [F]
    push_cast
    field_simp
  rw [← h₁, ← h₂]
  have he : ((z - x : ℝ) : ℂ) = (1 + t : ℂ) * ↑(y - x) := by
    rw [hz]
    push_cast
    ring
  rw [he] at hzx
  linear_combination hzx - (1 + t : ℂ) * hyx

private theorem norm_sum_window_le (a : ℕ → ℂ) {x y M : ℝ} (w : ℝ → ℝ)
    (hw : ∀ p ∈ Set.Ioc x y, 0 < p → w p ∈ Set.Icc 0 M) :
    ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, a n * (w n : ℂ)‖ ≤ M * ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ‖a n‖ := by
  rw [mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun n hn ↦ ?_)
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  have hn₀ := (Nat.zero_le _).trans_lt hl
  obtain ⟨hw₀, hw₁⟩ := hw n ⟨lt_of_not_ge fun h ↦ hl.not_ge (Nat.le_floor h),
    (Nat.le_floor_iff' hn₀.ne').mp hu⟩ (Nat.cast_pos.mpr hn₀)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw₀, mul_comm M]
  exact mul_le_mul_of_nonneg_left hw₁ (norm_nonneg _)

/-- The geometric second difference of the first Riesz sum is bounded by `r - 1`
times the sum of coefficient norms in the window. The coefficients may be complex. -/
theorem norm_rieszSum_geometricSecondDiff_le (a : ℕ → ℂ) {x r : ℝ} (hr : 1 ≤ r) :
    ‖rieszSum a (x * r * r) - (1 + r : ℂ) * rieszSum a (x * r) + (r : ℂ) * rieszSum a x‖ ≤
      (r - 1) * ∑ n ∈ Ioc ⌊x⌋₊ ⌊x * r * r⌋₊, ‖a n‖ := by
  rcases le_total x 0 with hx | hx
  · have hr₀ := zero_le_one.trans hr
    have h₁ := mul_nonpos_of_nonpos_of_nonneg hx hr₀
    have h₂ := mul_nonpos_of_nonpos_of_nonneg h₁ hr₀
    rw [rieszSum_eq_zero_of_le_one _ (h₂.trans zero_le_one),
      rieszSum_eq_zero_of_le_one _ (h₁.trans zero_le_one),
      rieszSum_eq_zero_of_le_one _ (hx.trans zero_le_one), mul_zero, mul_zero,
      sub_zero, add_zero, norm_zero]
    exact mul_nonneg (sub_nonneg.mpr hr) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  have h₁ := le_mul_of_one_le_right hx hr
  have h₂ := le_mul_of_one_le_right (hx.trans h₁) hr
  rw [rieszSum_triangle a h₁ h₂ (t := r) (by ring),
    ← sum_Ioc_consecutive _ (Nat.floor_mono h₁) (Nat.floor_mono h₂), mul_add]
  refine (norm_add_le ..).trans (add_le_add
    (norm_sum_window_le a (fun p ↦ r * (p - x) / p) ?_)
    (norm_sum_window_le a (fun p ↦ (x * r * r - p) / p) ?_))
  · intro p hp hp₀
    exact ⟨div_nonneg (mul_nonneg (zero_le_one.trans hr) (sub_nonneg.mpr hp.1.le)) hp₀.le,
      (div_le_iff₀ hp₀).mpr (by linarith [hp.2])⟩
  · intro p hp hp₀
    exact ⟨div_nonneg (sub_nonneg.mpr hp.2) hp₀.le, (div_le_iff₀ hp₀).mpr
      (by linarith [mul_le_mul_of_nonneg_right hp.1.le (zero_le_one.trans hr)])⟩

end TauCeti
