/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Series in the reciprocal powers of a real variable

For a real sequence `k : ℕ → ℝ`, this file studies `F y = ∑' s, k s * (y ^ s)⁻¹` as a function
of real `y > 0`. The set of `y > 0` where the series converges is upward closed. On `[z, ∞)`, for
a point `z > 0` of convergence, `F` is continuous and tends to `k 0` at infinity, and it is
strictly decreasing when `k` is nonnegative and some `k s` with `s ≠ 0` is positive. For a
nonnegative summable `k` with `k 0 = 0` and a positive `k s` with `s ≥ 2`, `F x` is compared with
`(∑' s, k s) * x⁻¹` on both sides of one.

## Main statements

* `TauCeti.summable_mul_inv_pow_of_le`: convergence at `z > 0` gives convergence at `y ≥ z`.
* `TauCeti.continuousOn_tsum_mul_inv_pow`: `F` is continuous on `Set.Ici z`.
* `TauCeti.tendsto_tsum_mul_inv_pow_atTop`: `F y → k 0` as `y → ∞`.
* `TauCeti.strictAntiOn_tsum_mul_inv_pow`: `F` is strictly decreasing on `Set.Ici z`.
* `TauCeti.tsum_mul_inv_pow_lt_tsum_mul_inv`: `F x < (∑' s, k s) * x⁻¹` for `x > 1`.
* `TauCeti.tsum_mul_inv_lt_tsum_mul_inv_pow`: `(∑' s, k s) * x⁻¹ < F x` for `0 < x < 1`.
-/

public section

open Filter Topology

namespace TauCeti

variable {k : ℕ → ℝ} {y z : ℝ}

/-- For `0 < z ≤ y`, the term `a * (y ^ s)⁻¹` is at most `a * (z ^ s)⁻¹` in absolute value. -/
theorem abs_mul_inv_pow_le_of_le (a : ℝ) (hz : 0 < z) (hzy : z ≤ y) (s : ℕ) :
    |a * (y ^ s)⁻¹| ≤ |a * (z ^ s)⁻¹| := by
  have hy : 0 < y := hz.trans_le hzy
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hy s)),
    abs_of_pos (inv_pos.2 (pow_pos hz s))]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hz s) (pow_le_pow_left₀ hz.le hzy s))
    (abs_nonneg a)

/-- If the series `∑ k s * (z ^ s)⁻¹` converges at `z > 0`, then it converges at every
`y ≥ z`. -/
theorem summable_mul_inv_pow_of_le (hz : 0 < z) (hzy : z ≤ y)
    (h : Summable fun s => k s * (z ^ s)⁻¹) : Summable fun s => k s * (y ^ s)⁻¹ :=
  Summable.of_norm_bounded h.abs fun s => by
    simpa only [Real.norm_eq_abs] using abs_mul_inv_pow_le_of_le (k s) hz hzy s

/-- If the series `∑ k s * (z ^ s)⁻¹` converges at `z > 0`, then its sum is continuous in `y`
on `Set.Ici z`. -/
theorem continuousOn_tsum_mul_inv_pow (hz : 0 < z) (h : Summable fun s => k s * (z ^ s)⁻¹) :
    ContinuousOn (fun y => ∑' s, k s * (y ^ s)⁻¹) (Set.Ici z) := by
  refine continuousOn_tsum (f := fun s y => k s * (y ^ s)⁻¹) (fun s => ?_) h.abs
    fun s y hy => ?_
  · exact continuousOn_const.mul ((continuousOn_pow s).inv₀ fun y hy =>
      pow_ne_zero s (hz.trans_le (Set.mem_Ici.1 hy)).ne')
  · simpa only [Real.norm_eq_abs] using abs_mul_inv_pow_le_of_le (k s) hz (Set.mem_Ici.1 hy) s

/-- If the series `∑ k s * (z ^ s)⁻¹` converges at some `z > 0`, then its sum tends to `k 0` as
`y → ∞`. -/
theorem tendsto_tsum_mul_inv_pow_atTop (hz : 0 < z) (h : Summable fun s => k s * (z ^ s)⁻¹) :
    Tendsto (fun y => ∑' s, k s * (y ^ s)⁻¹) atTop (𝓝 (k 0)) := by
  have hlim : ∀ s, Tendsto (fun y : ℝ => k s * (y ^ s)⁻¹) atTop
      (𝓝 (if s = 0 then k s else 0)) := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simpa [hs] using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hs)).const_mul (k s)
  have hbound : ∀ᶠ y in atTop, ∀ s, ‖k s * (y ^ s)⁻¹‖ ≤ |k s * (z ^ s)⁻¹| :=
    (eventually_ge_atTop z).mono fun y hy s => by
      simpa only [Real.norm_eq_abs] using abs_mul_inv_pow_le_of_le (k s) hz hy s
  simpa only [tsum_ite_eq] using
    tendsto_tsum_of_dominated_convergence (f := fun y s => k s * (y ^ s)⁻¹) h.abs hlim hbound

/-- If `k` is nonnegative, some `s ≠ 0` has `0 < k s`, and the series `∑ k s * (z ^ s)⁻¹`
converges at `z > 0`, then its sum is strictly decreasing in `y` on `Set.Ici z`. -/
theorem strictAntiOn_tsum_mul_inv_pow (hk : ∀ s, 0 ≤ k s) (hs : ∃ s ≠ 0, 0 < k s)
    (hz : 0 < z) (h : Summable fun s => k s * (z ^ s)⁻¹) :
    StrictAntiOn (fun y => ∑' s, k s * (y ^ s)⁻¹) (Set.Ici z) := by
  obtain ⟨s₀, hs₀, hks₀⟩ := hs
  intro x hx y _ hxy
  have hzx : z ≤ x := Set.mem_Ici.1 hx
  have hx0 : 0 < x := hz.trans_le hzx
  refine Summable.tsum_lt_tsum (i := s₀) (fun s => ?_) ?_
    (summable_mul_inv_pow_of_le hz (hzx.trans hxy.le) h) (summable_mul_inv_pow_of_le hz hzx h)
  · exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hx0 s) (pow_le_pow_left₀ hx0.le hxy.le s)) (hk s)
  · exact mul_lt_mul_of_pos_left
      (inv_strictAnti₀ (pow_pos hx0 s₀) (pow_lt_pow_left₀ hxy hx0.le hs₀)) hks₀

/-- If `k` is nonnegative and summable with `k 0 = 0`, some `s ≥ 2` has `0 < k s`, and
`1 < x`, then `∑' s, k s * (x ^ s)⁻¹ < (∑' s, k s) * x⁻¹`. -/
theorem tsum_mul_inv_pow_lt_tsum_mul_inv (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0) (hR : Summable k)
    (hs : ∃ s, 2 ≤ s ∧ 0 < k s) {x : ℝ} (hx : 1 < x) :
    ∑' s, k s * (x ^ s)⁻¹ < (∑' s, k s) * x⁻¹ := by
  obtain ⟨s₀, hs₀, hks₀⟩ := hs
  have hx0 : 0 < x := one_pos.trans hx
  rw [← tsum_mul_right]
  refine Summable.tsum_lt_tsum (i := s₀) (fun s => ?_) ?_
    (summable_mul_inv_pow_of_le one_pos hx.le
      (by simpa only [one_pow, inv_one, mul_one] using hR))
    (hR.mul_right x⁻¹)
  · rcases eq_or_ne s 0 with rfl | hs
    · simp [hk0]
    · exact mul_le_mul_of_nonneg_left (inv_anti₀ hx0 (le_self_pow₀ hx.le hs)) (hk s)
  · exact mul_lt_mul_of_pos_left (inv_strictAnti₀ hx0 (lt_self_pow₀ hx hs₀)) hks₀

/-- If `k` is nonnegative with `k 0 = 0`, some `s ≥ 2` has `0 < k s`, `0 < x < 1`, and
the series `∑ k s * (x ^ s)⁻¹` converges, then `(∑' s, k s) * x⁻¹ < ∑' s, k s * (x ^ s)⁻¹`. -/
theorem tsum_mul_inv_lt_tsum_mul_inv_pow (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0)
    (hs : ∃ s, 2 ≤ s ∧ 0 < k s) {x : ℝ} (hx0 : 0 < x) (hx : x < 1)
    (hsx : Summable fun s => k s * (x ^ s)⁻¹) :
    (∑' s, k s) * x⁻¹ < ∑' s, k s * (x ^ s)⁻¹ := by
  obtain ⟨s₀, hs₀, hks₀⟩ := hs
  have hR : Summable k := Summable.of_nonneg_of_le hk (fun s => le_mul_of_one_le_right (hk s)
    ((one_le_inv₀ (pow_pos hx0 s)).2 (pow_le_one₀ hx0.le hx.le))) hsx
  rw [← tsum_mul_right]
  refine Summable.tsum_lt_tsum (i := s₀) (fun s => ?_) ?_ (hR.mul_right x⁻¹) hsx
  · rcases eq_or_ne s 0 with rfl | hs
    · simp [hk0]
    · exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hx0 s) (pow_le_of_le_one hx0.le hx.le hs)) (hk s)
  · exact mul_lt_mul_of_pos_left
      (inv_strictAnti₀ (pow_pos hx0 s₀) (pow_lt_self_of_lt_one₀ hx0 hx hs₀)) hks₀

end TauCeti
