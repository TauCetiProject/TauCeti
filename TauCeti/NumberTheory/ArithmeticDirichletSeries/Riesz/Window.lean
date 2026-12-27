/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic

/-!
# Geometric windows for first Riesz sums

A combination of three Riesz sums with endpoints `x, xr, xr²` has a nonnegative
tent weight supported in `(x,xr²)`. The peak of the tent is `r - 1` at `xr`.
This controls the combination by the sharp sum of the norms of the coefficients
in that interval, without a rounding error at either endpoint.
-/

public section

open Finset

namespace TauCeti

/-- On the normalized coordinate `u = x / n`, the combination of ramps vanishes
for `u ≥ 1`, and otherwise lies between zero and `r - 1`. -/
theorem geometric_ramp_mem_Icc {r : ℝ} (hr : 1 ≤ r) (u : ℝ) :
    max (u * r * r - 1) 0 - (1 + r) * max (u * r - 1) 0 + r * max (u - 1) 0 ∈
      Set.Icc 0 (if 1 ≤ u then 0 else r - 1) := by
  have hr₀ := zero_le_one.trans hr
  by_cases hu : 1 ≤ u
  · have hur := one_le_mul_of_one_le_of_one_le hu hr
    rw [ite_eq_left hu, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hur),
      max_eq_left (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hur hr))]
    exact Set.mem_Icc.mpr (le_antisymm_iff.mp (show (0 : ℝ) = _ by ring))
  rw [ite_eq_right hu, max_eq_right (sub_nonpos.mpr (le_of_not_ge hu)), mul_zero, add_zero]
  rcases le_total 1 (u * r) with hur | hur
  · rw [max_eq_left (sub_nonneg.mpr hur),
      max_eq_left (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hur hr))]
    have h := mul_le_mul_of_nonneg_right (le_of_not_ge hu) hr₀
    constructor <;> linarith
  · rw [max_eq_right (sub_nonpos.mpr hur), mul_zero, sub_zero]
    refine ⟨le_max_right .., max_le ?_ (sub_nonneg.mpr hr)⟩
    linarith [mul_le_mul_of_nonneg_right hur hr₀]

private theorem abs_geometric_ramp_le {x r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n) :
    |max (x * r * r / n - 1) 0 - (1 + r) * max (x * r / n - 1) 0 +
      r * max (x / n - 1) 0| ≤ if n ≤ ⌊x⌋₊ then 0 else r - 1 := by
  have h := geometric_ramp_mem_Icc hr (x / n)
  simp only [div_mul_eq_mul_div, one_le_div (Nat.cast_pos.mpr hn),
    ← Nat.le_floor_iff' hn.ne'] at h
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The geometric second difference of the first Riesz sum is bounded by `r - 1`
times the sum of coefficient norms in the window. The coefficients may be complex. -/
theorem norm_rieszSum_geometric_sub_le (a : ℕ → ℂ) {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    ‖rieszSum a (x * r * r) - (1 + r : ℂ) * rieszSum a (x * r) + (r : ℂ) * rieszSum a x‖ ≤
      (r - 1) * ∑ n ∈ Ioc ⌊x⌋₊ ⌊x * r * r⌋₊, ‖a n‖ := by
  have h₁ := le_mul_of_one_le_right hx hr
  have h₂ := le_mul_of_one_le_right (hx.trans h₁) hr
  let N := ⌊x * r * r⌋₊
  rw [rieszSum_eq_sum_max_of_floor_le a (le_refl N),
    rieszSum_eq_sum_max_of_floor_le a (Nat.floor_mono h₂),
    rieszSum_eq_sum_max_of_floor_le a (Nat.floor_mono (h₁.trans h₂)), mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖a n‖ * (if n ≤ ⌊x⌋₊ then 0 else r - 1) := by
      refine sum_le_sum fun n hn ↦ ?_
      have hw := abs_geometric_ramp_le (x := x) hr (mem_Icc.mp hn).1
      rw [mul_left_comm (1 + r : ℂ), mul_left_comm (r : ℂ), ← mul_sub, ← mul_add, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs]
      exact hw
    _ = _ := by
      have hs : (Icc 1 N).filter (fun n ↦ ¬ n ≤ ⌊x⌋₊) = Ioc ⌊x⌋₊ N := by
        ext n
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
      rw [show Ioc ⌊x⌋₊ ⌊x * r * r⌋₊ = _ from hs.symm, sum_filter, mul_sum]
      exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp_all [mul_comm]

end TauCeti
