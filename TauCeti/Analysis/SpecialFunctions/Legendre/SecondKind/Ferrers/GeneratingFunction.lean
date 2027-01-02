/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Ferrers.Basic
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Legendre.SchlafliLaplace
import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Ferrers.Nat
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The generating function of the Ferrers functions of the second kind

With `Qₙ` the Ferrers function of the second kind `Complex.ferrersQ n 0`, for `-1 < x < 1` and
complex `|h| < 1` (DLMF 14.7.20),

`∑ₙ Qₙ(x) hⁿ = R⁻¹ log ((x - h + R) / √(1 - x²))`, `R = √(1 - 2 x h + h²)`.

The proof: `Qₙ(x)` grows at most linearly in `n`, so the sum `G(h)` is differentiable for `|h| < 1`,
and Bonnet's recurrence gives `R² G' + (h - x) G = -1`, that is `(R G)' = -1/R`. The function
`log (x - h + R)` has the same derivative, and at `h = 0` both sides are `Q₀(x)`.

## Main results

* `Complex.hasSum_ferrersQ_nat_mul_pow`: DLMF 14.7.20.

## References

* NIST Digital Library of Mathematical Functions, 14.7.20, <https://dlmf.nist.gov/14.7>.
-/

public section

open Polynomial Filter
open scoped ENNReal

namespace Complex

/-- `|Wₙ(x)| ≤ 4 (n + 1)` for `-1 ≤ x ≤ 1`. -/
private theorem norm_legendreW_le (n : ℕ) {x : ℝ} (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    ‖TauCeti.legendreW n (x : ℂ)‖ ≤ 4 * (n + 1) := by
  rw [TauCeti.legendreW_eq_sum_range]
  refine (norm_sum_le_of_le (Finset.range (n + 1)) (f := _) (n := fun _ ↦ (4 : ℝ))
    fun j hj ↦ ?_).trans (by simp [mul_comm])
  have hjn : (j : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Finset.mem_range.1 hj
  have hnum : ‖(1 - (-1 : ℂ) ^ (n + 1 - j)) * (2 * j + 1)‖ ≤ 2 * (2 * j + 1) := by
    rw [norm_mul]
    refine mul_le_mul ((norm_sub_le _ _).trans (by simp; norm_num)) ?_ (norm_nonneg _) two_pos.le
    exact_mod_cast (norm_natCast (2 * j + 1)).le
  have hden : (n : ℂ) + 1 - j = ((n + 1 - j : ℝ) : ℂ) := by push_cast; rfl
  have hden' : (n : ℂ) + j + 2 = ((n + j + 2 : ℝ) : ℂ) := by push_cast; rfl
  have h₁ : (1 : ℝ) ≤ n + 1 - j := by linarith
  have h₂ : (0 : ℝ) < n + j + 2 := by positivity
  calc _ ≤ 2 * (2 * j + 1) / ((n + 1 - j) * (n + j + 2)) * (1 : ℝ) := by
        rw [norm_mul, norm_div, hden, hden', ← ofReal_mul, norm_real,
          Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans h₁) h₂.le)]
        gcongr
        exact norm_legP_le_one j hx₀ hx₁
    _ ≤ 4 := by
        rw [mul_one, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h₁ h₂.le]

/-- `Qₙ(x)` grows at most linearly in `n`. -/
private theorem norm_ferrersQ_nat_le (x : ℝ) (n : ℕ) :
    ‖ferrersQ n 0 x‖ ≤ ‖ferrersQ 0 0 x‖ + 4 * n := by
  by_cases hx : -1 < x ∧ x < 1
  swap
  · rw [ferrersQ_ofReal_eq_zero hx, norm_zero]
    positivity
  obtain ⟨hx₀, hx₁⟩ := hx
  rcases n with _ | n
  · simp
  obtain ⟨hz₁, hz₂⟩ := one_sub_and_add_ofReal_mem_slitPlane_iff.mpr ⟨hx₀, hx₁⟩
  rw [ferrersQ_nat_add_one n hz₁ hz₂]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_legP_le_one _ hx₀.le hx₁.le)
  · exact_mod_cast norm_legendreW_le n hx₀.le hx₁.le

private theorem one_le_radius_ferrersQ (x : ℝ) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ferrersQ n 0 x).radius := by
  refine FormalMultilinearSeries.le_radius_ofScalars_of_summable _ fun z _ hz ↦ ?_
  have hz' : ‖(‖z‖ : ℝ)‖ < 1 := by
    rwa [norm_norm, ← ENNReal.ofReal_lt_one, ofReal_norm]
  have h₀ := (summable_geometric_of_norm_lt_one hz').mul_left ‖ferrersQ 0 0 x‖
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hz').mul_left 4
  refine Summable.of_norm_bounded (h₀.add h₁) fun n ↦ ?_
  rw [norm_mul, norm_pow, pow_one, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_ferrersQ_nat_le x n) (by positivity)

/-- The differential equation of the generating function. -/
private theorem equation_of_tsum {x : ℝ} (hx₀ : -1 < x) (hx₁ : x < 1) {h D : ℂ}
    (hD : HasSum (fun n : ℕ ↦ ferrersQ n 0 x * (n * h ^ (n - 1))) D) :
    (1 - 2 * x * h + h ^ 2) * D + (h - x) * ∑' n : ℕ, ferrersQ n 0 x * h ^ n = -1 := by
  obtain ⟨hz₁, hz₂⟩ := one_sub_and_add_ofReal_mem_slitPlane_iff.mpr ⟨hx₀, hx₁⟩
  have hQ₁ : ferrersQ (1 : ℕ) 0 x = x * ferrersQ 0 0 x - 1 := by
    have := ferrersQ_nat_add_one 0 hz₁ hz₂
    rwa [zero_add, legP_one, TauCeti.legendreW_zero] at this
  set G := ∑' n : ℕ, ferrersQ n 0 x * h ^ n
  have hG : HasSum (fun n : ℕ ↦ ferrersQ n 0 x * h ^ n) G := by
    refine (Summable.of_norm_bounded_eventually_nat (hD.summable.norm.mul_right ‖h‖) ?_).hasSum
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hk : (1 : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ)‖ := by
      rw [norm_natCast]
      exact_mod_cast hn
    rw [← norm_mul, Nat.add_sub_cancel, mul_assoc, mul_assoc, ← pow_succ, norm_mul, norm_mul,
      norm_mul]
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) hk
  have hD₁ := (hasSum_nat_add_iff' 1).2 hD
  have hD₂ := (hasSum_nat_add_iff' 2).2 hD
  have hG₁ := (hasSum_nat_add_iff' 1).2 hG
  have key := ((((hD₂.sub (hD₁.mul_left (2 * x * h))).sub (hG₁.mul_left (x : ℂ))).add
    (hD.mul_left (h ^ 2))).add (hG.mul_left h))
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0 := hasSum_zero
  have := key.unique (hzero.congr_fun fun n ↦ ?_)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    simp only [hQ₁] at this
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, zero_add,
      Nat.sub_self, pow_zero, mul_one] at this
    linear_combination this
  · have hb := add_two_mul_ferrersQ_nat_add_two n (x : ℂ)
    have hn : (h : ℂ) ^ 2 * (ferrersQ n 0 x * (n * h ^ (n - 1))) =
        n * ferrersQ n 0 x * h ^ (n + 1) := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel]
        ring
    rw [hn, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
    push_cast at hb ⊢
    linear_combination h ^ (n + 1) * hb

private theorem enorm_lt_radius_ferrersQ (x : ℝ) {t : ℂ} (ht : ‖t‖ < 1) :
    ‖t‖ₑ < (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ferrersQ n 0 x).radius := by
  refine lt_of_lt_of_le ?_ (one_le_radius_ferrersQ x)
  rwa [← ofReal_norm, ENNReal.ofReal_lt_one]

private theorem hasSum_tsum_ferrersQ (x : ℝ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ ferrersQ n 0 x * t ^ n) (∑' n : ℕ, ferrersQ n 0 x * t ^ n) := by
  simpa using TauCeti.hasSum_iteratedDeriv_tsum_mul_pow _ (enorm_lt_radius_ferrersQ x ht) 0

/-- The radicand avoids the branch cut throughout the unit disk. -/
private theorem radicand_mem_slitPlane {x : ℝ} (hx : x ^ 2 < 1) {t : ℂ} (ht : ‖t‖ < 1) :
    1 - 2 * x * t + t ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hi : (1 - 2 * x * t + t ^ 2).im = 0
  swap
  · exact Or.inr hi
  left
  simp only [pow_two, add_im, sub_im, mul_im, one_im, re_ofNat, im_ofNat, ofReal_im,
    ofReal_re, mul_re] at hi
  have he : (t.re - x) * t.im = 0 := by linear_combination hi / 2
  simp only [pow_two, add_re, sub_re, mul_re, one_re, re_ofNat, im_ofNat, ofReal_im,
    ofReal_re, mul_im]
  rcases mul_eq_zero.mp he with h | h
  · have hn := sq_norm_sub_sq_re t
    rw [← sub_eq_zero.mp h]
    nlinarith [norm_nonneg t]
  · nlinarith [sq_nonneg (t.re - x)]

/-- The two factors `R ± (x - t)` have positive product and their sum has nonnegative real part. -/
private theorem sub_add_sqrt_mem_slitPlane {x : ℝ} (hx : x ^ 2 < 1) (t : ℂ) :
    x - t + sqrt (1 - 2 * x * t + t ^ 2) ∈ slitPlane := by
  set R := sqrt (1 - 2 * x * t + t ^ 2)
  have hr : 0 ≤ R.re := sqrt_re_nonneg _
  let u := x - t + R
  have he : u * (2 * R - u) = 1 - (x : ℂ) ^ 2 := by
    dsimp [u]
    linear_combination sq_sqrt (1 - 2 * x * t + t ^ 2)
  have hp : 0 < (u * (2 * R - u)).re := by
    rw [he, ← ofReal_pow, sub_re, one_re, ofReal_re]
    exact sub_pos.mpr hx
  change u ∈ slitPlane
  rw [mem_slitPlane_iff]
  by_cases hi : u.im = 0
  · left
    simp only [mul_re, sub_re, re_ofNat, im_ofNat, hi, zero_mul] at hp
    by_contra! hu
    exact (mul_nonpos_of_nonpos_of_nonneg hu (by linarith : 0 ≤ 2 * R.re - u.re)).not_gt
      (by linarith)
  · exact Or.inr hi

/-- `R G - log (x - t + R)` has derivative zero in the unit disk. -/
private theorem hasDerivAt_sqrt_mul_tsum_sub_log {x : ℝ} {t : ℂ} (hx₀ : -1 < x) (hx₁ : x < 1)
    (ht : ‖t‖ < 1) :
    HasDerivAt (fun t : ℂ ↦ sqrt (1 - 2 * x * t + t ^ 2) *
      (∑' n : ℕ, ferrersQ n 0 x * t ^ n) - log (x - t + sqrt (1 - 2 * x * t + t ^ 2))) 0 t := by
  have hx : x ^ 2 < 1 := by nlinarith
  have hR := radicand_mem_slitPlane hx ht
  have hs := ne_zero_of_re_pos ((sqrt_re_pos_iff _).mpr hR)
  have hpos := sub_add_sqrt_mem_slitPlane hx t
  have hrad := enorm_lt_radius_ferrersQ x ht
  have hsqrt : HasDerivAt (fun t : ℂ ↦ sqrt (1 - 2 * x * t + t ^ 2))
      ((t - x) / sqrt (1 - 2 * x * t + t ^ 2)) t := by
    have h₁ : HasDerivAt (fun t : ℂ ↦ 1 - 2 * x * t + t ^ 2) (2 * (t - x)) t :=
      ((((hasDerivAt_id t).const_mul (2 * (x : ℂ))).const_sub 1).add
        (hasDerivAt_pow 2 t)).congr_deriv (by simp; ring)
    refine ((hasDerivAt_sqrt hR).comp t h₁).congr_deriv ?_
    rw [neg_div, cpow_neg, one_div, sqrt]
    ring
  have hGd := TauCeti.hasDerivAt_tsum_mul_pow _ hrad
  have hGs := TauCeti.hasSum_iteratedDeriv_tsum_mul_pow _ hrad 1
  simp only [Nat.descFactorial_one] at hGs
  rw [hGs.tsum_eq] at hGd
  have hode := equation_of_tsum hx₀ hx₁ hGs
  have hlog : HasDerivAt (fun t : ℂ ↦ log (x - t + sqrt (1 - 2 * x * t + t ^ 2)))
      (-(sqrt (1 - 2 * x * t + t ^ 2))⁻¹) t := by
    refine ((((hasDerivAt_id t).const_sub (x : ℂ)).add hsqrt).clog hpos).congr_deriv ?_
    simp only [id, Pi.add_apply]
    rw [div_eq_iff (slitPlane_ne_zero hpos), div_eq_mul_inv]
    linear_combination mul_inv_cancel₀ hs
  refine ((hsqrt.mul hGd).sub hlog).congr_deriv ?_
  refine mul_left_cancel₀ hs ?_
  field_simp
  rw [sq_sqrt]
  linear_combination hode

/-- **The generating function of the Ferrers functions of the second kind** (DLMF 14.7.20)
for complex `h` in the unit disk, with the principal square root and logarithm.
Outside `-1 < x < 1`, both sides vanish by the zero extension and the conventions for real
square root, division by zero and `Complex.log 0`. -/
theorem hasSum_ferrersQ_nat_mul_pow (x : ℝ) {h : ℂ} (hh : ‖h‖ < 1) :
    HasSum (fun n : ℕ ↦ ferrersQ n 0 x * h ^ n)
      (log ((x - h + sqrt (1 - 2 * x * h + h ^ 2)) / √(1 - x ^ 2)) /
        sqrt (1 - 2 * x * h + h ^ 2)) := by
  by_cases hx' : -1 < x ∧ x < 1
  swap
  · have hs : √(1 - x ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos <| by
      rcases not_and_or.1 hx' with h' | h' <;> nlinarith
    simp [ferrersQ_ofReal_eq_zero hx', hs]
  obtain ⟨hx₀, hx₁⟩ := hx'
  have hx : x ^ 2 < 1 := by nlinarith
  have h₁ : (0 : ℝ) < 1 - x := by linarith
  have h₂ : (0 : ℝ) < 1 + x := by linarith
  convert hasSum_tsum_ferrersQ x hh using 1
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun t ht ↦ (hasDerivAt_sqrt_mul_tsum_sub_log hx₀ hx₁
      (t := t) (by simpa using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hasDerivAt_sqrt_mul_tsum_sub_log hx₀ hx₁ (t := t) (by simpa using ht)).deriv)
    (show h ∈ Metric.ball (0 : ℂ) 1 by simpa using hh) (Metric.mem_ball_self one_pos)
  have h0 : ∑' n : ℕ, ferrersQ n 0 x * (0 : ℂ) ^ n = ferrersQ 0 0 x := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp
  have hR₀ : sqrt (1 - 2 * x * (0 : ℂ) + 0 ^ 2) = 1 := by simp
  have hlog : (Real.log √(1 - x ^ 2) : ℂ) = (log (1 + x) + log (1 - x)) / 2 := by
    rw [Real.log_sqrt (sub_pos.mpr hx).le, show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
      Real.log_mul h₂.ne' h₁.ne', ofReal_div, ofReal_add, ofReal_log h₂.le, ofReal_log h₁.le]
    push_cast
    rfl
  obtain ⟨hz₁, hz₂⟩ := one_sub_and_add_ofReal_mem_slitPlane_iff.mpr ⟨hx₀, hx₁⟩
  rw [h0, hR₀, sub_zero, add_comm (x : ℂ) 1, ferrersQ_zero_zero hz₁ hz₂] at hconst
  rw [log_div_ofReal (Real.sqrt_pos.mpr (sub_pos.mpr hx))
    (slitPlane_ne_zero (sub_add_sqrt_mem_slitPlane hx h)), hlog,
    div_eq_iff (ne_zero_of_re_pos ((sqrt_re_pos_iff _).mpr (radicand_mem_slitPlane hx hh)))]
  linear_combination -hconst

/-- DLMF 14.7.20 for real `h`, in terms of the real logarithm and square root. -/
theorem hasSum_ferrersQ_nat_mul_pow_ofReal (x : ℝ) {h : ℝ} (hh : |h| < 1) :
    HasSum (fun n : ℕ ↦ ferrersQ n 0 x * (h : ℂ) ^ n)
      (Real.log ((x - h + √(1 - 2 * x * h + h ^ 2)) / √(1 - x ^ 2)) /
        √(1 - 2 * x * h + h ^ 2) : ℝ) := by
  by_cases hx : x ^ 2 < 1
  swap
  · have hout : ¬(-1 < x ∧ x < 1) := by rintro ⟨h₁, h₂⟩; apply hx; nlinarith
    simp [ferrersQ_ofReal_eq_zero hout,
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx))]
  have hR : 0 < 1 - 2 * x * h + h ^ 2 := by nlinarith [sq_nonneg (h - x)]
  have hp : |x - h| < √(1 - 2 * x * h + h ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hpos : 0 < x - h + √(1 - 2 * x * h + h ^ 2) := by linarith [neg_abs_le (x - h)]
  convert hasSum_ferrersQ_nat_mul_pow x (h := h) (by simpa using hh) using 1
  rw [ofReal_div, ofReal_log (div_nonneg hpos.le (Real.sqrt_nonneg _)),
    ofReal_div, ofReal_add, ← sqrt_ofReal_of_nonneg hR.le]
  push_cast
  rfl

end Complex
