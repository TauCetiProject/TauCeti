/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Geometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Dilation
public import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.Chebyshev.LocalPowers

/-!
# A geometric window of width at most `√x log x`

Use the relative step `δ = (log R - 1/8) / R`, with `R = √x ≥ 256`.
The shift pays for the quadratic term in `(1 + δ) ^ 2`. The exact zero
weight leaves enough room to separate higher prime powers from primes.
-/

public section

open Real
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

open LFunctions PrimitiveDirichletCharacter

/-- Keep the signed real contribution of the Riesz remainder in the
geometric window. The two one-sided dilations have opposite orientations. -/
theorem rieszRemainder_re_le_psi_geometric (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
    x * (r - 1) * (r * log r) +
      (R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x).re ≤
      (r - 1) * (ψ (x * r * r) - ψ x) := by
  intro R
  let S := rieszSum (fun n ↦ (Λ n : ℂ))
  have hd (t : ℝ) : (S (t * r) - (r : ℂ) * S t).re ∈
      Set.Icc ((r - 1) * ψ t) ((r - 1) * ψ (t * r)) := by
    simpa only [S, Chebyshev.psi, Complex.ofReal_re] using
      rieszSum_dilate_mem_Icc (fun n ↦ (Λ n : ℂ)) (x := t) hr
        (fun _ _ ↦ by simp)
  have he : ((x * (r - 1) * (r * log r) : ℝ) : ℂ) +
      (R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x) =
      (S (x * r * r) - (r : ℂ) * S (x * r)) - (S (x * r) - (r : ℂ) * S x) := by
    unfold R S
    rw [rieszRemainder_one, rieszRemainder_one, rieszRemainder_one]
    by_cases hx : x = 0
    · simp only [hx, zero_mul, Complex.ofReal_zero]
      ring
    by_cases hr₀ : r = 0
    · simp [hr₀]
    rw [log_mul (mul_ne_zero hx hr₀) hr₀, log_mul hx hr₀]
    push_cast
    ring
  rw [← Complex.ofReal_re (x * (r - 1) * (r * log r)), ← Complex.add_re,
    he, Complex.sub_re, mul_sub (r - 1)]
  exact sub_le_sub (hd (x * r)).2 (hd x).1

private theorem window_log_size {R : ℝ} (hR : 256 ≤ R) :
    11 / 2 ≤ log R ∧ (log R) ^ 2 ≤ R / 6 := by
  have hr : 0 < R := by linarith
  have hl := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 8)
    (show (2 : ℝ) ^ 8 ≤ R by norm_num; exact hR)
  rw [log_pow, Nat.cast_ofNat] at hl
  have hu : 11 / 2 ≤ log R := by linarith [log_two_gt_d9]
  refine ⟨hu, ?_⟩
  have hs : 16 ≤ √R := le_sqrt_of_sq_le (by norm_num; exact hR)
  have ht := log_le_sub_one_of_pos (by positivity : 0 < √R / 2 ^ 3)
  rw [log_div (by positivity) (by norm_num), log_sqrt hr.le, log_pow, Nat.cast_ofNat] at ht
  have h : log R ≤ 2 / 5 * √R := by linarith [log_two_lt_d9]
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ log R) h 2
  rw [mul_pow, sq_sqrt hr.le] at hh
  linarith

private theorem window_step_le {R δ : ℝ} (hR : 256 ≤ R)
    (hδ : δ * R = log R - 1 / 8) :
    0 < δ ∧ δ ≤ 1 / 32 ∧ δ * log R ≤ 1 / 6 := by
  have hr : 0 < R := by linarith
  obtain ⟨hl, hl'⟩ := window_log_size hR
  have hd : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ * R) hr.le
  have h : δ * log R ≤ 1 / 6 := by
    apply le_of_mul_le_mul_right _ hr
    rw [mul_right_comm, hδ]
    nlinarith
  exact ⟨hd, by nlinarith, h⟩

private theorem log_window_lower {D : ℝ} (hD : 16 / 3 ≤ D) :
    163 / 100 ≤ log D := by
  have h := self_sub_one_le_mul_log (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have h' := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2 * (4 / 3))
    (show (2 : ℝ) ^ 2 * (4 / 3) ≤ D by linarith)
  rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at h'
  linarith [log_two_gt_d9]

private theorem log_two_pi_lower : 69 / 40 ≤ log (2 * π) := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5)
    (show (2 : ℝ) ^ 5 ≤ (2 * π) ^ 2 by nlinarith [pi_gt_three])
  rw [log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  linarith [log_two_gt_d9]

/-- The logarithmic factor in the zero sum pays for the main term up to
`log R - 11/4`. -/
private theorem window_weight_factor {R δ : ℝ} (hR : 256 ≤ R)
    (hδ : δ * R = log R - 1 / 8) :
    1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π) ≤ log R - 11 / 4 := by
  obtain ⟨hd, hd', _⟩ := window_step_le hR hδ
  have h := log_window_lower (show 16 / 3 ≤ δ * R by linarith [(window_log_size hR).1])
  rw [log_mul hd.ne' (by linarith)] at h
  linarith [one_half_lt_eulerMascheroniConstant, log_two_pi_lower]

private theorem window_weight_sqrt {R δ : ℝ} (hR : 256 ≤ R)
    (hδ : δ * R = log R - 1 / 8) :
    √(1 + δ) * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π)) ≤
      δ * R - 5 / 2 := by
  obtain ⟨hd, _, hd'⟩ := window_step_le hR hδ
  have hs : √(1 + δ) ≤ 1 + δ / 2 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hl := (window_log_size hR).1
  calc
    _ ≤ √(1 + δ) * (log R - 11 / 4) :=
      mul_le_mul_of_nonneg_left (window_weight_factor hR hδ) (sqrt_nonneg _)
    _ ≤ (1 + δ / 2) * (log R - 11 / 4) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    _ ≤ _ := by linarith

private theorem psi_geometric_lower {x δ : ℝ} (h : RiemannHypothesis)
    (hx : 65536 ≤ x) (hδ : δ * √x = log (√x) - 1 / 8) :
    249 / 100 * √x < ψ (x * (1 + δ) * (1 + δ)) - ψ x := by
  have hx₀ : 0 < x := by linarith
  have hR : 256 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  obtain ⟨hd, hd', _⟩ := window_step_le hR hδ
  have ht := norm_rieszRemainder_geometric_le_of_riemannHypothesis h (by linarith : 1 ≤ x)
    hd.le
  have hm := rieszRemainder_re_le_psi_geometric x (r := 1 + δ) (by linarith)
  dsimp only at ht hm
  rw [add_sub_cancel_left] at hm
  have hmain := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log
    (show 0 ≤ 1 + δ by positivity)) (mul_nonneg hx₀.le hd.le)
  rw [add_sub_cancel_left] at hmain
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans ht)).1
  rw [sqrt_mul hx₀.le] at hre
  have hw := mul_le_mul_of_nonneg_left (window_weight_sqrt hR hδ)
    (show 0 ≤ δ * √x by positivity)
  have he : δ * √x * (δ * √x) = x * δ * δ := by
    rw [← sq, mul_pow, sq_sqrt hx₀.le]
    ring
  rw [mul_sub (δ * √x), he] at hw
  have hg : (2 + 2 * (1 + δ)) / x ^ 2 < δ * √x / 100 := by
    refine lt_of_lt_of_le (b := 1 / 100) ?_ ?_
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · linarith [(window_log_size hR).1]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hre, hm, hw, hg, hmain]

private theorem window_width {x δ : ℝ} (hx : 65536 ≤ x)
    (hδ : δ * √x = log (√x) - 1 / 8) :
    x * (1 + δ) * (1 + δ) ≤ x + √x * log x := by
  have hx₀ : 0 < x := by linarith
  have hR : 256 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  have hs := pow_le_pow_left₀ (show 0 ≤ δ * √x from mul_nonneg
    (window_step_le hR hδ).1.le (sqrt_nonneg _))
    (show δ * √x ≤ log (√x) by linarith) 2
  rw [mul_pow, sq_sqrt hx₀.le] at hs
  have he := congrArg (fun a ↦ √x * a) hδ
  rw [← mul_assoc, mul_comm (√x) δ, mul_assoc, mul_self_sqrt hx₀.le,
    log_sqrt hx₀.le] at he
  linarith only [hs, he, (window_log_size hR).2, sqrt_nonneg x]

/-- The increase of `ψ` on an explicit short interval, including all prime powers. -/
theorem psi_sub_lower_of_riemannHypothesis (h : RiemannHypothesis) {x : ℝ} (hx : 65536 ≤ x) :
    249 / 100 * √x < ψ (x + √x * log x) - ψ x := by
  let δ := (log (√x) - 1 / 8) / √x
  have hp : 0 < x := by linarith
  have he : δ * √x = log (√x) - 1 / 8 := div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne'
  exact (psi_geometric_lower h hx he).trans_le
    (sub_le_sub_right (Chebyshev.psi_mono (window_width hx he)) _)

private theorem window_size {x : ℝ} (hx : 65536 ≤ x) :
    11 ≤ log x ∧ x + √x * log x ≤ 17 / 16 * x := by
  have hx₀ : 0 < x := by linarith
  have hR : 256 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  obtain ⟨h₁, h₂⟩ := window_log_size hR
  rw [log_sqrt hx₀.le] at h₁ h₂
  have h : log x ≤ √x / 16 := by nlinarith
  have he := mul_le_mul_of_nonneg_left h (sqrt_nonneg x)
  rw [← mul_div_assoc, mul_self_sqrt hx₀.le] at he
  constructor <;> linarith

/-- On this window the higher prime powers cost less than `(7/5)(33/32) √x`.
The remaining mass is carried by primes. -/
theorem theta_sub_lower_of_riemannHypothesis (h : RiemannHypothesis) {x : ℝ} (hx : 65536 ≤ x) :
    33 / 32 * √x < θ (x + √x * log x) - θ x := by
  obtain ⟨-, hy⟩ := window_size hx
  have hx₀ : 0 < x := by linarith
  have hψ := Chebyshev.psi_sub_psi_le_theta_sub_theta_add_theta_sqrt
    (x := x) (y := x + √x * log x) (by linarith)
  have hθ : θ (√(x + √x * log x)) ≤ 7 / 5 * (33 / 32 * √x) := by
    refine (Chebyshev.theta_le_log4_mul_x (sqrt_nonneg _)).trans ?_
    apply mul_le_mul _ _ (sqrt_nonneg _) (by norm_num)
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
      linarith [log_two_lt_d9]
    · apply sqrt_le_iff.mpr
      rw [mul_pow, sq_sqrt hx₀.le]
      exact ⟨by positivity, by linarith⟩
  linarith [psi_sub_lower_of_riemannHypothesis h hx, sqrt_pos.mpr hx₀]

/-- Every interval `(x, x + √x log x]` with `x ≥ 65536` contains more than
`√x / log x` primes, assuming RH. -/
theorem sqrt_div_log_lt_card_primes_of_riemannHypothesis
    (h : RiemannHypothesis) {x : ℝ} (hx : 65536 ≤ x) :
    √x / log x <
      (↑(Finset.card ((Finset.Ioc ⌊x⌋₊ ⌊x + √x * log x⌋₊).filter Nat.Prime)) : ℝ) := by
  obtain ⟨hl, hy⟩ := window_size hx
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  refine lt_of_lt_of_le ?_ (Chebyshev.theta_sub_theta_div_log_le_card hy
    (show 1 < 17 / 16 * x by linarith))
  rw [lt_div_iff₀ (log_pos (by linarith))]
  refine lt_of_le_of_lt ?_ (theta_sub_lower_of_riemannHypothesis h hx)
  calc
    _ ≤ √x / log x * (33 / 32 * log x) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (sqrt_nonneg _) hl₀.le)
      rw [log_mul (by norm_num) hx₀.ne']
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 16)]
    _ = _ := by field_simp

end TauCeti
