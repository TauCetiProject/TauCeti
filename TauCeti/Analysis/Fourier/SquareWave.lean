/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import TauCeti.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The square wave and the Gibbs phenomenon

The partial sums `S_n(x) = ∑_{k < n} sin((2k + 1)x) / (2k + 1)` of the Fourier series of the square
wave converge to `π / 4` on `(0, π)`, but near the jump at `0` they overshoot: at `x = π / (2n)`
they tend to `Si(π) / 2 > π / 4`, where `Si` is the sine integral `Real.sineIntegral`. This is the
**Gibbs phenomenon**.

Both statements come from one comparison. Since `2 ∑_{k < n} cos((2k + 1)t) = sin(2nt) / sin t`,
the partial sum is `½ ∫₀ˣ sin(2nt) / sin t dt`. Replacing `1 / sin t` by its polar part `1 / t`
gives `½ Si(2nx)`, with the remainder `R_n(x) = ½ ∫₀ˣ (1 / sin t - 1 / t) sin(2nt) dt`. The kernel
`1 / sin t - 1 / t` is nonnegative and nondecreasing on `[0, π)`, so the second mean value theorem
gives `|R_n(x)| ≤ (1 / sin b - 1 / b) / (2n)` for `|x| ≤ b < π`.

The bound cannot hold with one constant on all of `[-π, π]`, as is printed in DLMF 6.16.4: every
term of `S_n(π)` vanishes, so `R_n(π) = -½ Si(2nπ) → -π / 4`.

## Main results

* `TauCeti.sum_sin_odd_div_odd_eq_integral`, `TauCeti.sum_sin_odd_div_odd_eq_sineIntegral_add`:
  DLMF 6.16.2 and 6.16.3, the two integral formulas for `S_n(x)`, for every real `x`.
* `TauCeti.abs_sum_sin_odd_div_odd_sub_le`: the corrected form of DLMF 6.16.4, with an explicit
  constant, `|S_n(x) - ½ Si(2nx)| ≤ (1 / sin b - 1 / b) / (2n)` for `|x| ≤ b < π`.
* `TauCeti.tendsto_sum_sin_odd_div_odd`: DLMF 6.16.1, `S_n(x) → (π / 4) sign(sin x)` for every
  real `x`.
* `TauCeti.tendsto_sum_sin_odd_div_odd_div`: `S_n(u / (2n)) → Si(u) / 2` for every real `u`, the
  profile of the partial sums at the scale `1 / n` around the jump.
* `TauCeti.tendsto_sum_sin_odd_div_odd_gibbs`: the Gibbs phenomenon, `S_n(π / (2n)) → Si(π) / 2`.
  The limit exceeds `π / 4` by `Real.pi_div_two_lt_sineIntegral_pi`.
* `TauCeti.tendsto_sum_sin_odd_div_odd_sub_sineIntegral_pi`: `R_n(π) → -π / 4`.

## References

* NIST *Digital Library of Mathematical Functions*, §6.16(i), <https://dlmf.nist.gov/6.16#i>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §7.3.5.
-/

public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace TauCeti

/-- The closed form `2 ∑_{k < n} cos((2k + 1)t) = sin(2nt) / sin t`, wherever `sin t ≠ 0`. -/
private theorem two_mul_sum_cos_odd {t : ℝ} (ht : sin t ≠ 0) (n : ℕ) :
    2 * ∑ k ∈ range n, cos ((2 * k + 1) * t) = sin (2 * n * t) / sin t := by
  have h := sin_mul_sum_cos n (2 * t) t
  have h₁ : ∑ k ∈ range n, cos (2 * t * k + t) = ∑ k ∈ range n, cos ((2 * k + 1) * t) :=
    sum_congr rfl fun k _ ↦ by ring_nf
  rw [mul_div_cancel_left₀ t two_ne_zero, h₁, show (n * (2 * t) / 2 : ℝ) = n * t by ring,
    show ((n - 1) * (2 * t) / 2 + t : ℝ) = n * t by ring] at h
  rw [eq_div_iff ht, mul_assoc 2 (n : ℝ) t, sin_two_mul]
  linear_combination 2 * h

/-- The sine vanishes only on a null set. -/
private theorem ae_sin_ne_zero : ∀ᵐ t : ℝ, sin t ≠ 0 := by
  simpa using
    (countable_setOf_mul_cos_add_mul_sin_eq (a := 0) (.inr one_ne_zero) 0).ae_notMem volume

/-- `sin(2nt) / sin t` is integrable on every interval: it is a trigonometric polynomial almost
everywhere. -/
private theorem intervalIntegrable_sin_two_mul_div_sin (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ sin (2 * n * t) / sin t) volume a b := by
  have h : Continuous fun t : ℝ ↦ 2 * ∑ k ∈ range n, cos ((2 * k + 1) * t) := by fun_prop
  refine (h.intervalIntegrable a b).congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_sin_ne_zero] with t ht using two_mul_sum_cos_odd ht n

/-- **DLMF 6.16.2**, first form: `∑_{k < n} sin((2k + 1)x) / (2k + 1) = ½ ∫₀ˣ sin(2nt) / sin t dt`
for every real `x`. -/
theorem sum_sin_odd_div_odd_eq_integral (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, sin ((2 * k + 1) * x) / (2 * k + 1) =
      (∫ t in (0 : ℝ)..x, sin (2 * n * t) / sin t) / 2 := by
  have hterm (k : ℕ) : ∫ t in (0 : ℝ)..x, cos ((2 * k + 1) * t) =
      sin ((2 * k + 1) * x) / (2 * k + 1) := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ cos t) (by positivity), integral_cos]
    simp [div_eq_inv_mul]
  have hae : ∫ t in (0 : ℝ)..x, sin (2 * n * t) / sin t =
      ∫ t in (0 : ℝ)..x, 2 * ∑ k ∈ range n, cos ((2 * k + 1) * t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_sin_ne_zero] with t ht _ using (two_mul_sum_cos_odd ht n).symm
  rw [hae, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [hterm]
  ring

/-- **DLMF 6.16.2–6.16.3**: for every real `x`,
`∑_{k < n} sin((2k + 1)x) / (2k + 1) = ½ Si(2nx) + ½ ∫₀ˣ (1 / sin t - 1 / t) sin(2nt) dt`. -/
theorem sum_sin_odd_div_odd_eq_sineIntegral_add (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, sin ((2 * k + 1) * x) / (2 * k + 1) =
      sineIntegral (2 * n * x) / 2 +
        (∫ t in (0 : ℝ)..x, ((sin t)⁻¹ - t⁻¹) * sin (2 * n * t)) / 2 := by
  have h : ∫ t in (0 : ℝ)..x, ((sin t)⁻¹ - t⁻¹) * sin (2 * n * t) =
      (∫ t in (0 : ℝ)..x, sin (2 * n * t) / sin t) - ∫ t in (0 : ℝ)..x, sin (2 * n * t) / t := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_sin_two_mul_div_sin n 0 x)
      (intervalIntegrable_sin_mul_div _ 0 x)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h, integral_sin_mul_div_eq_sub, sum_sin_odd_div_odd_eq_integral, mul_zero, sineIntegral_zero]
  ring

/-- The remainder bound at a point `x ∈ [0, π)`. -/
private theorem abs_integral_kernel_mul_sin_le {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < π) (n : ℕ) :
    |∫ t in (0 : ℝ)..x, ((sin t)⁻¹ - t⁻¹) * sin (2 * n * t)| ≤ ((sin x)⁻¹ - x⁻¹) / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < 2 * n := by positivity
  have hmono : MonotoneOn (fun t ↦ (sin t)⁻¹ - t⁻¹) (Set.Icc 0 x) :=
    monotoneOn_inv_sin_sub_inv.mono (Set.Icc_subset_Ico_right hx)
  have hnonneg : 0 ≤ (sin x)⁻¹ - x⁻¹ := by
    simpa using hmono (Set.left_mem_Icc.2 hx₀) (Set.right_mem_Icc.2 hx₀) hx₀
  obtain ⟨ξ, -, h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hx₀ (by simp)
    hmono ((by fun_prop : Continuous fun t : ℝ ↦ sin (2 * n * t)).intervalIntegrable 0 x)
  have hsin : |∫ t in ξ..x, sin (2 * n * t)| ≤ 1 / n := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ sin t) hn'.ne', integral_sin,
      smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn', inv_mul_eq_div,
      show (1 : ℝ) / n = 2 / (2 * n) by field_simp]
    gcongr
    exact abs_cos_sub_cos_le_two _ _
  rw [h, abs_mul, abs_of_nonneg hnonneg, div_eq_mul_one_div]
  gcongr

/-- **DLMF 6.16.4**, corrected and with an explicit constant: for `|x| ≤ b < π`, the partial sum
`∑_{k < n} sin((2k + 1)x) / (2k + 1)` differs from `½ Si(2nx)` by at most
`(1 / sin b - 1 / b) / (2n)`. In particular the difference is `O(1 / n)` uniformly on `[-b, b]`. -/
theorem abs_sum_sin_odd_div_odd_sub_le {b x : ℝ} (hb : b < π) (hx : |x| ≤ b) (n : ℕ) :
    |∑ k ∈ range n, sin ((2 * k + 1) * x) / (2 * k + 1) - sineIntegral (2 * n * x) / 2| ≤
      ((sin b)⁻¹ - b⁻¹) / (2 * n) := by
  wlog hx₀ : 0 ≤ x generalizing x
  · have h := this (x := -x) (by rwa [abs_neg]) (by linarith)
    simp only [mul_neg, sin_neg, sineIntegral_neg, neg_div, sum_neg_distrib, neg_sub_neg] at h
    rwa [abs_sub_comm]
  rw [abs_of_nonneg hx₀] at hx
  rw [sum_sin_odd_div_odd_eq_sineIntegral_add, add_sub_cancel_left, abs_div, abs_two]
  calc _ ≤ ((sin x)⁻¹ - x⁻¹) / n / 2 := by
        gcongr
        exact abs_integral_kernel_mul_sin_le hx₀ (hx.trans_lt hb) n
    _ ≤ ((sin b)⁻¹ - b⁻¹) / n / 2 := by
        have h := monotoneOn_inv_sin_sub_inv ⟨hx₀, hx.trans_lt hb⟩ ⟨hx₀.trans hx, hb⟩ hx
        gcongr
    _ = _ := by ring

/-- The remainder bound tends to `0`. -/
private theorem tendsto_const_div_two_mul_natCast (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (2 * n)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

/-- `½ Si(2nx) → (π / 4) sign x` as `n → ∞`. -/
private theorem tendsto_sineIntegral_two_mul_natCast_mul_div_two (x : ℝ) :
    Tendsto (fun n : ℕ ↦ sineIntegral (2 * n * x) / 2) atTop (𝓝 (π / 4 * Real.sign x)) := by
  have h := ((tendsto_sineIntegral_mul_atTop x).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).div_const 2
  rwa [show π / 2 * Real.sign x / 2 = π / 4 * Real.sign x by ring] at h

/-- **The Fourier series of the square wave** (DLMF 6.16.1): for every real `x`, the partial sums
`∑_{k < n} sin((2k + 1)x) / (2k + 1)` tend to `(π / 4) sign(sin x)`. The limit is `π / 4` on
`(0, π)`, `0` at the multiples of `π`, and `-π / 4` on `(-π, 0)`. -/
theorem tendsto_sum_sin_odd_div_odd (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, sin ((2 * k + 1) * x) / (2 * k + 1)) atTop
      (𝓝 (π / 4 * Real.sign (sin x))) := by
  -- Both sides change sign under `x ↦ x + π`, so it suffices to treat `x ∈ [0, π)`.
  have hsum (n : ℕ) : Function.Antiperiodic
      (fun x : ℝ ↦ ∑ k ∈ range n, sin ((2 * k + 1) * x) / (2 * k + 1)) π := fun x ↦ by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show (2 * k + 1) * (x + π) = (2 * k + 1) * x + π + k * (2 * π) by ring,
      sin_add_nat_mul_two_pi, sin_add_pi, neg_div]
  have hsign : Function.Antiperiodic (fun x : ℝ ↦ π / 4 * Real.sign (sin x)) π := fun x ↦ by
    simp [Real.sign_neg]
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico pi_pos x 0
  rw [zero_add] at hm
  suffices h : Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, sin ((2 * k + 1) * (x + m • π)) / (2 * k + 1))
      atTop (𝓝 (π / 4 * Real.sign (sin (x + m • π)))) by
    have h' := h.const_smul (Int.negOnePow m : ℤ)
    have hsum' := fun n ↦ (hsum n).add_zsmul_eq (x := x) m
    have hsign' := hsign.add_zsmul_eq (x := x) m
    simpa only [hsum', hsign', smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul] using h'
  generalize x + m • π = y at hm
  rcases hm.1.eq_or_lt with rfl | hy
  · simp
  have hlim := tendsto_sineIntegral_two_mul_natCast_mul_div_two y
  have hrem : Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, sin ((2 * k + 1) * y) / (2 * k + 1) -
      sineIntegral (2 * n * y) / 2) atTop (𝓝 0) :=
    squeeze_zero_norm (abs_sum_sin_odd_div_odd_sub_le hm.2 (abs_of_pos hy).le)
      (tendsto_const_div_two_mul_natCast _)
  rw [sign_of_pos hy] at hlim
  rw [sign_of_pos (sin_pos_of_pos_of_lt_pi hy hm.2)]
  simpa using hrem.add hlim

/-- **The profile of the partial sums at the jump**: for every real `u`, the partial sums
`∑_{k < n} sin((2k + 1)x) / (2k + 1)` at `x = u / (2n)` tend to `Si(u) / 2`. -/
theorem tendsto_sum_sin_odd_div_odd_div (u : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, sin ((2 * k + 1) * (u / (2 * n))) / (2 * k + 1)) atTop
      (𝓝 (sineIntegral u / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_two_mul_natCast ((sin 1)⁻¹ - 1⁻¹))
  have hu : ∀ᶠ n : ℕ in atTop, |u / (2 * n)| < 1 := by
    simpa using (tendsto_const_div_two_mul_natCast u).abs.eventually_lt_const (by simp)
  filter_upwards [hu, eventually_ne_atTop 0] with n hn hn₀
  have h := abs_sum_sin_odd_div_odd_sub_le (by linarith [two_le_pi]) hn.le n
  rwa [mul_div_cancel₀ u (by positivity)] at h

/-- **The Gibbs phenomenon** (DLMF §6.16(i)): at `x = π / (2n)` the partial sums of
`∑ sin((2k + 1)x) / (2k + 1)` tend to `Si(π) / 2`. This is larger than the value `π / 4` of the
series on `(0, π)`, by `Real.pi_div_two_lt_sineIntegral_pi`. -/
theorem tendsto_sum_sin_odd_div_odd_gibbs :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, sin ((2 * k + 1) * (π / (2 * n))) / (2 * k + 1)) atTop
      (𝓝 (sineIntegral π / 2)) :=
  tendsto_sum_sin_odd_div_odd_div π

/-- At `x = π` the difference between the partial sum `∑_{k < n} sin((2k + 1)x) / (2k + 1)` and
`½ Si(2nx)` tends to `-π / 4`, so the bound `O(1 / n)` of
`TauCeti.abs_sum_sin_odd_div_odd_sub_le` is not uniform on `[-π, π]`. -/
theorem tendsto_sum_sin_odd_div_odd_sub_sineIntegral_pi :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, sin ((2 * k + 1) * π) / (2 * k + 1) -
      sineIntegral (2 * n * π) / 2) atTop (𝓝 (-(π / 4))) := by
  simpa [sign_of_pos pi_pos] using
    (tendsto_sum_sin_odd_div_odd π).sub (tendsto_sineIntegral_two_mul_natCast_mul_div_two π)

end TauCeti
