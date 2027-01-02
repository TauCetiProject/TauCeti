/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.ZeroWeight
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# An explicit bound for a geometric zeta window

Evaluating the first Riesz formula at the ratio turns the exact critical-line
weight into logarithms and a nonnegative prime sum. Discarding that sum
gives an explicit estimate for every nonnegative relative increment.
-/

public section

open Real
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

open LFunctions PrimitiveDirichletCharacter

/-- Express the square weight at any ratio in terms of the first Riesz sum. -/
theorem rieszZeroSeries_zeta_weight_eq {r : ℝ} (hr : 1 ≤ r) :
    let Z := rieszZeroSeries zetaEntireCompletion
    (r + 1) * (Z 1).re - 2 * (Z r).re + 2 * (rieszSum (fun n ↦ (Λ n : ℂ)) r).re =
      (r + 1) * log ((r + 1) / 2) + (r - 1) *
        (2 * log r - log (r - 1) - eulerMascheroniConstant - log (2 * π)) := by
  intro Z
  have he := rieszRemainder_one_eq_riemannZetaRieszZeroSide hr
  rw [rieszRemainder_one, riemannZetaRieszZeroSide_def, rieszGammaCorrection_two hr] at he
  have hre := congrArg Complex.re he
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] at hre
  unfold Z
  rw [rieszZeroSeries_zetaEntireCompletion_one, Complex.ofReal_re,
    log_div (by linarith) (by norm_num),
    show 4 * π = 2 * (2 * π) by ring, log_mul (by norm_num) (by positivity)]
  linarith only [hre]

/-- A uniform estimate, with a logarithmic saving for small increments. -/
theorem rieszZeroSeries_zeta_weight_le {δ : ℝ} (hd : 0 ≤ δ) :
    let Z := rieszZeroSeries zetaEntireCompletion
    (1 + δ + 1) * (Z 1).re - 2 * (Z (1 + δ)).re ≤
      δ * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π)) := by
  intro Z
  have hs : 0 ≤ (rieszSum (fun n ↦ (Λ n : ℂ)) (1 + δ)).re := by
    rw [rieszSum_eq_sum_max_of_floor_le _ le_rfl]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (le_max_right ..)
  have he := rieszZeroSeries_zeta_weight_eq (by linarith : 1 ≤ 1 + δ)
  dsimp only at he
  rw [add_sub_cancel_left] at he
  unfold Z
  have h := log_le_sub_one_of_pos (by positivity : 0 < (1 + δ + 1) / 2)
  have h' := log_le_sub_one_of_pos (by positivity : 0 < 1 + δ)
  linear_combination he + 2 * hs + (1 + δ + 1) * h + 2 * δ * h'

/-- The two negative-even-pole tails have a quadratic decay, with no unknown
constant. -/
private theorem norm_gamma_even_le {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    ‖rieszGammaCorrection 2 2 y‖ ≤ 1 / x ^ 2 := by
  have hy₀ : 0 < y := by linarith
  have h₁ : ‖rieszGammaCorrection 2 2 1‖ ≤ 1 := by
    rw [rieszGammaCorrection_two le_rfl, Complex.norm_real, Real.norm_eq_abs,
      log_one, sub_self, zero_mul, show (1 : ℝ) + 1 = 2 by norm_num]
    exact abs_le.mpr ⟨by linarith [log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  refine (norm_rieszGammaCorrection_le (by norm_num) (by norm_num) (hx.trans hy)).trans ?_
  calc
    _ ≤ 1 * x ^ (-(2 : ℝ)) :=
      mul_le_mul h₁ (rpow_le_rpow_of_nonpos (by linarith) hy (by norm_num)) (by positivity)
        zero_le_one
    _ = _ := by rw [one_mul, rpow_neg (by linarith), rpow_two, one_div]

open Complex in
private theorem norm_gamma_geometric_le {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) :
    let G := rieszGammaCorrection 2 2
    ‖G (x * r * r) - (1 + r : ℂ) * G (x * r) + (r : ℂ) * G x‖ ≤ (2 + 2 * r) / x ^ 2 := by
  intro G
  have hxy := le_mul_of_one_le_right (zero_le_one.trans hx) hr
  have hxx := hxy.trans (le_mul_of_one_le_right ((zero_le_one.trans hx).trans hxy) hr)
  have hr₀ := zero_le_one.trans hr
  refine (norm_add_le ..).trans ((add_le_add_left (norm_sub_le ..) _).trans ?_)
  rw [norm_mul, norm_mul, ← ofReal_one, ← ofReal_add, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr₀, abs_of_nonneg (by linarith : 0 ≤ 1 + r)]
  calc
    _ ≤ 1 / x ^ 2 + (1 + r) * (1 / x ^ 2) + r * (1 / x ^ 2) := by
      exact add_le_add (add_le_add (norm_gamma_even_le hx hxx)
        (mul_le_mul_of_nonneg_left (norm_gamma_even_le hx hxy) (by positivity)))
        (mul_le_mul_of_nonneg_left (norm_gamma_even_le hx le_rfl) hr₀)
    _ = _ := by ring

/-- Geometric differences remove the affine terms in the prime-side
formula. On the critical line the remaining zero weight is explicit. -/
theorem norm_rieszRemainder_geometric_le_of_riemannHypothesis (h : RiemannHypothesis)
    {x δ : ℝ} (hx : 1 ≤ x) (hd : 0 ≤ δ) :
    let r := 1 + δ
    let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
    ‖R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x‖ ≤
      √(x * r) * (δ * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π))) +
        (2 + 2 * r) / x ^ 2 := by
  intro r R
  have hr : 1 ≤ r := by unfold r; linarith
  have hxr := one_le_mul_of_one_le_of_one_le hx hr
  let Z := rieszZeroSeries zetaEntireCompletion
  let G := rieszGammaCorrection 2 2
  have he : R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x =
      (Z (x * r * r) - (1 + r : ℂ) * Z (x * r) + (r : ℂ) * Z x) +
      (G (x * r * r) - (1 + r : ℂ) * G (x * r) + (r : ℂ) * G x) := by
    unfold R Z G
    rw [rieszRemainder_one_eq_riemannZetaRieszZeroSide (one_le_mul_of_one_le_of_one_le hxr hr),
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hxr,
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hx]
    simp only [riemannZetaRieszZeroSide_def]
    ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ?_ (norm_gamma_geometric_le hx hr))
  exact (norm_rieszZeroSeries_zeta_geometric_le_of_riemannHypothesis h
    (zero_le_one.trans hx) (zero_le_one.trans hr)).trans
      (mul_le_mul_of_nonneg_left (rieszZeroSeries_zeta_weight_le hd) (sqrt_nonneg _))

end TauCeti
