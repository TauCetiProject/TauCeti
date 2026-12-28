/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Spline.Cubic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.HermiteInterpolation
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Calculus.Taylor.ThirdOrder
import TauCeti.Data.Fin.Basic

/-!
# The error bounds of Hall and Meyer for complete cubic splines

Let `s` be the complete cubic spline interpolant of a function `f` of class `C⁴` on
`[x 0, x n]`: it agrees with `f` at the breakpoints and has the slopes of `f` at the two end
points. If `|f⁽⁴⁾| ≤ L` and every step `x (i + 1) - x i` is at most `h`, then on `[x 0, x n]`

`|f - s| ≤ (5 / 384) L h⁴`, `|f' - s'| ≤ (1 / 24) L h³`, `|f'' - s''| ≤ (3 / 8) L h²`,

whatever the ratios of the steps. The third derivative of `s` jumps at the breakpoints. Inside a
piece of length `d` its error is at most `(d / 2 + h² / (2 d)) L`, which is at most
`((K + K⁻¹) / 2) L h` if `h ≤ K d`. The first two constants cannot be improved; this is proved in
`TauCeti.Analysis.Spline.Cubic.HallMeyer.Sharp`.

The error `e = f - s` vanishes at the breakpoints and is of class `C²`. Across a breakpoint, the
continuity of `e''` gives an equation between the slopes of `e` at three consecutive breakpoints,
and the continuity of `e'` one between the values of `e''`. Both systems are diagonally dominant,
and give `|e'| ≤ L h³ / 24` and `|e''| ≤ L h² / 4` at the breakpoints. Between two breakpoints
the bound for `e` follows from the error `L h⁴ / 384` of cubic Hermite interpolation, and the bounds
for its derivatives from the Taylor residuals of `e` at a point towards both ends of the piece.

## Main definitions

* `TauCeti.hallMeyerConst k`: the constants `5 / 384`, `1 / 24` and `3 / 8` for `k = 0, 1, 2`.

## Main statements

* `TauCeti.IsCubicSpline.abs_iteratedDerivWithin_sub_le_hallMeyerConst`: the bounds for the
  function and its first two derivatives.
* `TauCeti.IsCubicSpline.abs_iteratedDerivWithin_three_sub_le`: the bound for the third derivative
  inside a piece, in terms of the length of that piece.
* `TauCeti.completeSpline_error_le_hallMeyer`: all four bounds on a mesh with `h ≤ K d` for the
  length `d` of every piece.
* `TauCeti.completeSpline_error_le_two`: the constant-two bounds of Stoer and Bulirsch.
* `TauCeti.tendstoUniformlyOn_iteratedDerivWithin_completeSpline`,
  `TauCeti.eventually_abs_iteratedDerivWithin_three_sub_completeSpline_lt`: convergence of the
  interpolants and their derivatives as the mesh size tends to `0`.

## References

* C. A. Hall and W. W. Meyer, *Optimal error bounds for cubic spline interpolation*,
  J. Approximation Theory 16 (1976), 105–122.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorem (2.4.3.3), p. 109, and its footnote.
-/

public section

open Filter Polynomial Set
open scoped NNReal Topology

namespace TauCeti

/-- The constants of Hall and Meyer in the error bounds for a complete cubic spline and its first
two derivatives. The value for `k > 2` has no meaning. -/
noncomputable def hallMeyerConst : ℕ → ℝ
  | 0 => 5 / 384
  | 1 => 1 / 24
  | _ => 3 / 8

/-- The constant of Hall and Meyer for the function. -/
@[simp]
theorem hallMeyerConst_zero : hallMeyerConst 0 = 5 / 384 := (rfl)

/-- The constant of Hall and Meyer for the first derivative. -/
@[simp]
theorem hallMeyerConst_one : hallMeyerConst 1 = 1 / 24 := (rfl)

/-- The constant of Hall and Meyer for the second derivative. -/
@[simp]
theorem hallMeyerConst_two : hallMeyerConst 2 = 3 / 8 := (rfl)

/-- The constants of Hall and Meyer are positive. -/
theorem hallMeyerConst_pos (k : ℕ) : 0 < hallMeyerConst k := by
  rw [hallMeyerConst.eq_def]
  split <;> norm_num

/-! ### Inequalities between real numbers -/

/-- A two-sided bound scaled by `c ≥ 0`, in the linear form used by `linarith` below. -/
private lemma neg_mul_le_and_mul_le {c x B : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ B) :
    -(c * B) ≤ c * x ∧ c * x ≤ c * B := by
  rw [← abs_le, abs_mul, abs_of_nonneg hc]
  gcongr

/-- Cancellation of a factor `d ≠ 0` in a bound of an absolute value. -/
private lemma abs_le_of_abs_mul_le {d x B : ℝ} (hd : d ≠ 0) (h : |d * x| ≤ |d| * B) : |x| ≤ B :=
  le_of_mul_le_mul_left (abs_mul d x ▸ h) (abs_pos.2 hd)

/-- The equation for the slopes at a breakpoint `m` where `|e'|` is maximal. -/
private lemma abs_le_of_slope_rows {a b h M m l r N : ℝ} (ha : 0 < a) (hb : 0 < b) (hah : a ≤ h)
    (hbh : b ≤ h) (hM : 0 ≤ M) (hl : |2 * m + l - a / 2 * N| ≤ M * a ^ 3 / 24)
    (hr : |2 * m + r + b / 2 * N| ≤ M * b ^ 3 / 24) (hlm : |l| ≤ |m|) (hrm : |r| ≤ |m|) :
    |m| ≤ M * h ^ 3 / 24 := by
  have h₁ := neg_mul_le_and_mul_le hb.le hl
  have h₂ := neg_mul_le_and_mul_le ha.le hr
  have h₃ := neg_mul_le_and_mul_le hb.le hlm
  have h₄ := neg_mul_le_and_mul_le ha.le hrm
  have key : 2 * (a + b) * |m| ≤
      b * (M * a ^ 3 / 24) + a * (M * b ^ 3 / 24) + (b * |m| + a * |m|) := by
    rw [← abs_of_pos (by positivity : 0 < 2 * (a + b)), ← abs_mul, abs_le]
    constructor <;> linarith
  have ha3 : a ^ 2 * b ≤ h ^ 3 := by
    calc a ^ 2 * b ≤ h ^ 2 * h := by gcongr
      _ = h ^ 3 := by ring
  have hb3 : b ^ 2 * a ≤ h ^ 3 := by
    calc b ^ 2 * a ≤ h ^ 2 * h := by gcongr
      _ = h ^ 3 := by ring
  have h₅ := mul_le_mul_of_nonneg_left ha3 (mul_nonneg hM ha.le)
  have h₆ := mul_le_mul_of_nonneg_left hb3 (mul_nonneg hM hb.le)
  refine le_of_mul_le_mul_left ?_ (add_pos ha hb)
  linarith

/-- The equation for the second derivatives at a breakpoint `N` where `|e''|` is maximal. -/
private lemma abs_le_of_moment_rows {a b h M m l r N : ℝ} (ha : 0 < a) (hb : 0 < b) (hah : a ≤ h)
    (hbh : b ≤ h) (hM : 0 ≤ M) (hl : |a * (2 * N + l) - 6 * m| ≤ M * a ^ 3 / 4)
    (hr : |b * (2 * N + r) + 6 * m| ≤ M * b ^ 3 / 4) (hlN : |l| ≤ |N|) (hrN : |r| ≤ |N|) :
    |N| ≤ M * h ^ 2 / 4 := by
  have h₃ := neg_mul_le_and_mul_le ha.le hlN
  have h₄ := neg_mul_le_and_mul_le hb.le hrN
  have key : 2 * (a + b) * |N| ≤ M * a ^ 3 / 4 + M * b ^ 3 / 4 + (a * |N| + b * |N|) := by
    rw [← abs_of_pos (by positivity : 0 < 2 * (a + b)), ← abs_mul]
    rw [abs_le] at hl hr ⊢
    constructor <;> linarith
  have h₅ : M * a * a ^ 2 ≤ M * a * h ^ 2 := by gcongr
  have h₆ : M * b * b ^ 2 ≤ M * b * h ^ 2 := by gcongr
  refine le_of_mul_le_mul_left ?_ (add_pos ha hb)
  linarith

/-- A cubic polynomial vanishing at `a` and `b`, with slopes at most `B` there, is at most
`B (b - a) / 4` on `[a, b]`. -/
private lemma abs_eval_hermiteCubic_le {a b m₀ m₁ B t : ℝ} (hab : a < b) (h₀ : |m₀| ≤ B)
    (h₁ : |m₁| ≤ B) (ht : t ∈ Icc a b) :
    |(hermiteCubic a b 0 m₀ 0 m₁).eval t| ≤ B * (b - a) / 4 := by
  have hd : 0 < b - a := sub_pos.2 hab
  have hp := sub_nonneg.2 ht.1
  have hq := sub_nonneg.2 ht.2
  have hB : 0 ≤ B := (abs_nonneg _).trans h₀
  have e : (b - a) ^ 2 * (hermiteCubic a b 0 m₀ 0 m₁).eval t =
      (t - a) * (b - t) ^ 2 * m₀ - (t - a) ^ 2 * (b - t) * m₁ := by
    rw [eval_hermiteCubic]
    field_simp
    ring
  have t₀ := neg_mul_le_and_mul_le (c := (t - a) * (b - t) ^ 2) (by positivity) h₀
  have t₁ := neg_mul_le_and_mul_le (c := (t - a) ^ 2 * (b - t)) (by positivity) h₁
  have h₂ : 0 ≤ B * (b - a) * ((t - a) - (b - t)) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ (pow_pos hd 2)
  rw [← abs_of_pos (pow_pos hd 2), ← abs_mul, e, abs_of_pos (pow_pos hd 2), abs_le]
  constructor <;> linarith

/-- The polynomial inequality behind `abs_slope_le`. -/
private lemma slope_majorant_le {p q h : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hh : p + q ≤ h) :
    p * q * (p + q) * (q * |q - 2 * p| + p * (2 * q - p)) * h ^ 3 +
        q ^ 2 * p ^ 4 * (3 * q * (q - p) + (p + q) * |q - 2 * p|) +
        p ^ 2 * q ^ 4 * (3 * p * (q - p) + (p + q) * (2 * q - p)) ≤
      p * q * (p + q) ^ 3 * h ^ 3 := by
  have hq : 0 < q := hp.trans_le hpq
  have hh3 : 0 ≤ h ^ 3 - (p + q) ^ 3 := sub_nonneg.2 (by gcongr)
  rcases le_total (2 * p) q with hc | hc
  · rw [abs_of_nonneg (by linarith)]
    have h₁ : 0 ≤ p * q * (p + q) * (2 * p * (p + q)) * (h ^ 3 - (p + q) ^ 3) := by positivity
    have h₂ : 0 ≤ p ^ 2 * q * (2 * p ^ 5 + 12 * p ^ 4 * q + 24 * p ^ 3 * q ^ 2 +
      20 * p ^ 2 * q ^ 3 + 6 * p * q ^ 4) := by positivity
    linarith
  · rw [abs_of_nonpos (by linarith)]
    have h₁ : 0 ≤ p * q * (p + q) * (2 * (p ^ 2 + q * (q - p))) * (h ^ 3 - (p + q) ^ 3) := by
      have := sub_nonneg.2 hpq
      positivity
    have h₂ : 0 ≤ p * q * (2 * p ^ 6 + 4 * p ^ 5 * q + 8 * p ^ 4 * q ^ 2 + 6 * p ^ 3 * q ^ 3 +
      2 * p ^ 2 * q ^ 4 + 4 * p * q ^ 5 + 2 * q ^ 6) := by positivity
    linarith

/-- The slope of `e` inside a piece, from the slopes `m₀`, `m₁` at its ends and the residuals
`α`, `β` towards the left and `γ`, `δ` towards the right end. -/
private lemma abs_slope_le {p q h M u m₀ m₁ α β γ δ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hh : p + q ≤ h) (hM : 0 ≤ M) (h₀ : |m₀| ≤ M * h ^ 3 / 24) (h₁ : |m₁| ≤ M * h ^ 3 / 24)
    (hα : |α| ≤ M * p ^ 4 / 24) (hβ : |β| ≤ M * p ^ 4 / 24)
    (hγ : |γ| ≤ M * q ^ 4 / 24) (hδ : |δ| ≤ M * q ^ 4 / 24)
    (hu : p * q * (p + q) ^ 3 * u =
      p * q * (p + q) * (q * (q - 2 * p) * m₀ + p * (p - 2 * q) * m₁) +
        q ^ 2 * (3 * q * (q - p) * α - (p + q) * (q - 2 * p) * β) -
        p ^ 2 * (3 * p * (p - q) * γ - (p + q) * (p - 2 * q) * δ)) :
    |u| ≤ M * h ^ 3 / 24 := by
  -- Reflecting the piece exchanges its ends and changes the sign of the slopes.
  wlog hpq : p ≤ q generalizing p q u m₀ m₁ α β γ δ
  · rw [← abs_neg]
    exact this (p := q) (q := p) (m₀ := -m₁) (m₁ := -m₀) hq hp (by linarith) (by rwa [abs_neg])
      (by rwa [abs_neg]) hγ hδ hα hβ (by linear_combination -hu) (le_of_not_ge hpq)
  have _hqp := sub_nonneg.2 hpq
  have _hqp' : 0 ≤ 2 * q - p := by linarith
  have t₁ := neg_mul_le_and_mul_le (c := p * q * (p + q) * q) (by positivity)
    ((abs_mul (q - 2 * p) m₀).trans_le (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)))
  have t₂ := neg_mul_le_and_mul_le (c := p * q * (p + q) * p * (2 * q - p)) (by positivity) h₁
  have t₃ := neg_mul_le_and_mul_le (c := q ^ 2 * (3 * q * (q - p))) (by positivity) hα
  have t₄ := neg_mul_le_and_mul_le (c := q ^ 2 * (p + q)) (by positivity)
    ((abs_mul (q - 2 * p) β).trans_le (mul_le_mul_of_nonneg_left hβ (abs_nonneg _)))
  have t₅ := neg_mul_le_and_mul_le (c := p ^ 2 * (3 * p * (q - p))) (by positivity) hγ
  have t₆ := neg_mul_le_and_mul_le (c := p ^ 2 * (p + q) * (2 * q - p)) (by positivity) hδ
  have hmaj := mul_le_mul_of_nonneg_left (slope_majorant_le hp hpq hh) (by positivity : 0 ≤ M / 24)
  have hpos : 0 < p * q * (p + q) ^ 3 := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  rw [← abs_of_pos hpos, ← abs_mul, hu, abs_of_pos hpos, abs_le]
  constructor <;> linarith

/-- The second derivative of `e` inside a piece, from its values `N₀`, `N₁` at the ends and the
first-order residuals `ρ`, `σ` towards the ends. -/
private lemma abs_moment_le {p q h M u N₀ N₁ ρ σ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p + q) (hh : p + q ≤ h) (hM : 0 ≤ M) (h₀ : |N₀| ≤ M * h ^ 2 / 4)
    (h₁ : |N₁| ≤ M * h ^ 2 / 4) (hρ : |ρ| ≤ M * p ^ 2 / 2) (hσ : |σ| ≤ M * q ^ 2 / 2)
    (hu : (p + q) * u = q * N₀ + p * N₁ - q * ρ - p * σ) :
    |u| ≤ 3 / 8 * M * h ^ 2 := by
  have t₁ := neg_mul_le_and_mul_le hq h₀
  have t₂ := neg_mul_le_and_mul_le hp h₁
  have t₃ := neg_mul_le_and_mul_le hq hρ
  have t₄ := neg_mul_le_and_mul_le hp hσ
  have hs : p * q ≤ h ^ 2 / 4 := by
    have : (p + q) ^ 2 ≤ h ^ 2 := by gcongr
    linarith [sq_nonneg (p - q)]
  have h₅ := mul_le_mul_of_nonneg_left hs (mul_nonneg hM hpq.le)
  refine le_of_mul_le_mul_left ?_ hpq
  rw [← abs_of_pos hpq, ← abs_mul, hu, abs_of_pos hpq, abs_le]
  constructor <;> linarith

/-- The third derivative of `e` inside a piece, from the values `N₀`, `N₁` of the second one at
the ends and the first-order residuals `ρ`, `σ` towards the ends. -/
private lemma abs_third_le {p q h M u N₀ N₁ ρ σ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p + q) (hM : 0 ≤ M) (h₀ : |N₀| ≤ M * h ^ 2 / 4)
    (h₁ : |N₁| ≤ M * h ^ 2 / 4) (hρ : |ρ| ≤ M * p ^ 2 / 2) (hσ : |σ| ≤ M * q ^ 2 / 2)
    (hu : (p + q) * u = N₁ - N₀ - σ + ρ) :
    |u| ≤ ((p + q) / 2 + h ^ 2 / (2 * (p + q))) * M := by
  have h₅ : 0 ≤ M * (p * q) := by positivity
  refine le_of_mul_le_mul_left ?_ hpq
  have e : (p + q) * (((p + q) / 2 + h ^ 2 / (2 * (p + q))) * M) =
      ((p + q) ^ 2 + h ^ 2) * M / 2 := by
    field_simp
  rw [e, ← abs_of_pos hpq, ← abs_mul, hu, abs_of_pos hpq]
  rw [abs_le] at h₀ h₁ hρ hσ ⊢
  constructor <;> linarith

/-! ### The error on one piece -/

/-- A function `e` vanishing at `a` and `b`, with successive derivatives `e₁`, `e₂`, `e₃` within
`[a, b]`, the last one `M`-Lipschitz, and with the error bound of cubic Hermite interpolation: the
properties of the error on one piece. -/
private structure IsPieceError (M : ℝ≥0) (a b : ℝ) (e e₁ e₂ e₃ : ℝ → ℝ) : Prop where
  deriv_zero : ∀ r ∈ Icc a b, HasDerivWithinAt e (e₁ r) (Icc a b) r
  deriv_one : ∀ r ∈ Icc a b, HasDerivWithinAt e₁ (e₂ r) (Icc a b) r
  deriv_two : ∀ r ∈ Icc a b, HasDerivWithinAt e₂ (e₃ r) (Icc a b) r
  lipschitz : LipschitzOnWith M e₃ (Icc a b)
  left : e a = 0
  right : e b = 0
  hermite : ∀ t ∈ Icc a b,
    |e t - (hermiteCubic a b 0 (e₁ a) 0 (e₁ b)).eval t| ≤ M * (b - a) ^ 4 / 384

namespace IsPieceError

variable {M : ℝ≥0} {a b h t : ℝ} {e e₁ e₂ e₃ : ℝ → ℝ}

/-- The equation between the slopes at two distinct zeros of `e` and the second derivative at the
first of them. -/
private lemma slope_row (H : IsPieceError M a b e e₁ e₂ e₃) {s u : ℝ} (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (hsu : s ≠ u) (hs0 : e s = 0) (hu0 : e u = 0) :
    |2 * e₁ s + e₁ u + (u - s) / 2 * e₂ s| ≤ M * |u - s| ^ 3 / 24 := by
  have key := norm_three_smul_sub_sub_smul_sub_smul_le_of_lipschitzOnWith H.deriv_zero H.deriv_one
    H.deriv_two H.lipschitz hs hu
  simp only [hs0, hu0, smul_eq_mul, Real.norm_eq_abs] at key
  refine abs_le_of_abs_mul_le (sub_ne_zero.2 hsu.symm) ?_
  rw [← abs_neg]
  convert key using 1
  · congr 1; ring
  · rw [← Even.pow_abs (by decide : Even 4)]; ring

/-- The equation between the second derivatives at two distinct zeros of `e` and the slope at the
first of them. -/
private lemma moment_row (H : IsPieceError M a b e e₁ e₂ e₃) {s u : ℝ} (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (hsu : s ≠ u) (hs0 : e s = 0) (hu0 : e u = 0) :
    |(u - s) * (2 * e₂ s + e₂ u) + 6 * e₁ s| ≤ M * |u - s| ^ 3 / 4 := by
  have key := norm_six_smul_sub_sub_smul_sub_smul_le_of_lipschitzOnWith H.deriv_zero H.deriv_one
    H.deriv_two H.lipschitz hs hu
  simp only [hs0, hu0, smul_eq_mul, Real.norm_eq_abs] at key
  refine abs_le_of_abs_mul_le (sub_ne_zero.2 hsu.symm) ?_
  rw [← abs_neg]
  convert key using 1
  · congr 1; ring
  · rw [← Even.pow_abs (by decide : Even 4)]; ring

private lemma slope_row_left (H : IsPieceError M a b e e₁ e₂ e₃) (hab : a < b) :
    |2 * e₁ a + e₁ b + (b - a) / 2 * e₂ a| ≤ M * (b - a) ^ 3 / 24 := by
  simpa only [abs_of_pos (sub_pos.2 hab)] using
    H.slope_row (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.ne H.left H.right

private lemma slope_row_right (H : IsPieceError M a b e e₁ e₂ e₃) (hab : a < b) :
    |2 * e₁ b + e₁ a - (b - a) / 2 * e₂ b| ≤ M * (b - a) ^ 3 / 24 := by
  have h := H.slope_row (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le) hab.ne' H.right H.left
  rw [abs_sub_comm a b, abs_of_pos (sub_pos.2 hab)] at h
  convert h using 2
  ring

private lemma moment_row_left (H : IsPieceError M a b e e₁ e₂ e₃) (hab : a < b) :
    |(b - a) * (2 * e₂ a + e₂ b) + 6 * e₁ a| ≤ M * (b - a) ^ 3 / 4 := by
  simpa only [abs_of_pos (sub_pos.2 hab)] using
    H.moment_row (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.ne H.left H.right

private lemma moment_row_right (H : IsPieceError M a b e e₁ e₂ e₃) (hab : a < b) :
    |(b - a) * (2 * e₂ b + e₂ a) - 6 * e₁ b| ≤ M * (b - a) ^ 3 / 4 := by
  have h := H.moment_row (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le) hab.ne' H.right H.left
  rw [abs_sub_comm a b, abs_of_pos (sub_pos.2 hab)] at h
  rw [← abs_neg]
  convert h using 2
  ring

/-- The bounds for the value and the slope inside a piece. -/
private lemma abs_le_and_abs_le (H : IsPieceError M a b e e₁ e₂ e₃) (hab : a < b)
    (hh : b - a ≤ h) (h₀ : |e₁ a| ≤ M * h ^ 3 / 24) (h₁ : |e₁ b| ≤ M * h ^ 3 / 24)
    (ht : t ∈ Icc a b) : |e t| ≤ 5 / 384 * M * h ^ 4 ∧ |e₁ t| ≤ 1 / 24 * M * h ^ 3 := by
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  have hα := norm_sub_sub_smul_sub_smul_sub_smul_le_of_lipschitzOnWith H.deriv_zero H.deriv_one
    H.deriv_two H.lipschitz ht ha
  have hγ := norm_sub_sub_smul_sub_smul_sub_smul_le_of_lipschitzOnWith H.deriv_zero H.deriv_one
    H.deriv_two H.lipschitz ht hb
  have hβ := norm_three_smul_sub_sub_smul_sub_smul_le_of_lipschitzOnWith H.deriv_zero H.deriv_one
    H.deriv_two H.lipschitz ht ha
  have hδ := norm_three_smul_sub_sub_smul_sub_smul_le_of_lipschitzOnWith H.deriv_zero H.deriv_one
    H.deriv_two H.lipschitz ht hb
  rw [show (a - t) ^ 4 = (t - a) ^ 4 by ring] at hα hβ
  simp only [H.left, H.right, smul_eq_mul, Real.norm_eq_abs] at hα hβ hγ hδ
  have hpq : t - a + (b - t) = b - a := by ring
  refine ⟨?_, ?_⟩
  · have hd := sub_pos.2 hab
    have hh0 : 0 < h := hd.trans_le hh
    have h₂ := abs_add_le (e t - (hermiteCubic a b 0 (e₁ a) 0 (e₁ b)).eval t)
      ((hermiteCubic a b 0 (e₁ a) 0 (e₁ b)).eval t)
    rw [sub_add_cancel] at h₂
    calc |e t| ≤ M * (b - a) ^ 4 / 384 + M * h ^ 3 / 24 * (b - a) / 4 :=
          h₂.trans (add_le_add (H.hermite t ht) (abs_eval_hermiteCubic_le hab h₀ h₁ ht))
      _ ≤ M * h ^ 4 / 384 + M * h ^ 3 / 24 * h / 4 := by gcongr
      _ = 5 / 384 * M * h ^ 4 := by ring
  rw [one_div_mul_eq_div, div_mul_eq_mul_div]
  rcases ht.1.eq_or_lt with rfl | hat
  · exact h₀
  rcases ht.2.eq_or_lt with rfl | htb
  · exact h₁
  exact abs_slope_le (sub_pos.2 hat) (sub_pos.2 htb) (by linarith) M.coe_nonneg h₀ h₁ hα hβ hγ hδ
    (by ring)

/-- The bounds for the second and the third derivative inside a piece. -/
private lemma abs_le_and_abs_le' (H : IsPieceError M a b e e₁ e₂ e₃) (hab : a < b)
    (hh : b - a ≤ h) (h₀ : |e₂ a| ≤ M * h ^ 2 / 4) (h₁ : |e₂ b| ≤ M * h ^ 2 / 4)
    (ht : t ∈ Icc a b) : |e₂ t| ≤ 3 / 8 * M * h ^ 2 ∧
      |e₃ t| ≤ ((b - a) / 2 + h ^ 2 / (2 * (b - a))) * M := by
  have hρ := norm_sub_sub_smul_le_of_lipschitzOnWith H.deriv_two H.lipschitz ht
    (left_mem_Icc.2 hab.le)
  have hσ := norm_sub_sub_smul_le_of_lipschitzOnWith H.deriv_two H.lipschitz ht
    (right_mem_Icc.2 hab.le)
  rw [show (a - t) ^ 2 = (t - a) ^ 2 by ring] at hρ
  simp only [smul_eq_mul, Real.norm_eq_abs] at hρ hσ
  have hpq : t - a + (b - t) = b - a := by ring
  refine ⟨abs_moment_le (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2) (by linarith) (by linarith)
    M.coe_nonneg h₀ h₁ hρ hσ (by ring), ?_⟩
  rw [← hpq]
  exact abs_third_le (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2) (by linarith) M.coe_nonneg h₀ h₁ hρ hσ
    (by ring)

end IsPieceError

/-! ### The error at the breakpoints -/

section Breakpoints

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {M : ℝ≥0} {h : ℝ} {e e₁ e₂ : ℝ → ℝ}

/-- The slopes of the error at the breakpoints. -/
private lemma abs_slope_breakpoint_le (hx : StrictMono x)
    (hh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (he : ∀ i : Fin n, ∃ e₃, IsPieceError M (x i.castSucc) (x i.succ) e e₁ e₂ e₃)
    (h₀ : e₁ (x 0) = 0) (h₁ : e₁ (x (Fin.last n)) = 0) (hh0 : 0 ≤ h) (i : Fin (n + 1)) :
    |e₁ (x i)| ≤ M * h ^ 3 / 24 := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i ↦ |e₁ (x i)|
  refine (hj i).trans ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [h₀, abs_zero]
    positivity
  rcases eq_or_ne j (Fin.last n) with rfl | hjn
  · rw [h₁, abs_zero]
    positivity
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj0
  obtain ⟨l, hl⟩ := Fin.exists_castSucc_eq.2 hjn
  obtain ⟨_, Hk⟩ := he k
  obtain ⟨_, Hl⟩ := he l
  have rl := Hl.slope_row_left (hx l.castSucc_lt_succ)
  rw [hl] at rl
  exact abs_le_of_slope_rows (sub_pos.2 (hx k.castSucc_lt_succ))
    (sub_pos.2 (hl ▸ hx l.castSucc_lt_succ)) (hh k) (hl ▸ hh l) M.coe_nonneg
    (Hk.slope_row_right (hx k.castSucc_lt_succ)) rl (hj _) (hj _)

/-- The second derivatives of the error at the breakpoints. -/
private lemma abs_moment_breakpoint_le (hx : StrictMono x) (hn : 0 < n)
    (hh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (he : ∀ i : Fin n, ∃ e₃, IsPieceError M (x i.castSucc) (x i.succ) e e₁ e₂ e₃)
    (h₀ : e₁ (x 0) = 0) (h₁ : e₁ (x (Fin.last n)) = 0) (i : Fin (n + 1)) :
    |e₂ (x i)| ≤ M * h ^ 2 / 4 := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i ↦ |e₂ (x i)|
  refine (hj i).trans ?_
  -- At an end point the equation of the only adjacent piece is used twice.
  rcases eq_or_ne j (Fin.last n) with rfl | hjn
  · obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 (show Fin.last n ≠ 0 by simpa [Fin.ext_iff] using hn.ne')
    obtain ⟨_, Hk⟩ := he k
    have hpos := hx k.castSucc_lt_succ
    have r := Hk.moment_row_right hpos
    have hhk := hh k
    rw [hk] at r hpos hhk
    rw [h₁, mul_zero] at r
    exact abs_le_of_moment_rows (m := 0) (sub_pos.2 hpos) (sub_pos.2 hpos) hhk hhk M.coe_nonneg
      (by rwa [mul_zero]) (by rwa [mul_zero, add_zero, ← sub_zero (_ * _)]) (hj _) (hj _)
  obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hjn
  obtain ⟨_, Hl⟩ := he l
  have hposl := hx l.castSucc_lt_succ
  have rl := Hl.moment_row_left hposl
  rcases eq_or_ne l.castSucc 0 with hj0 | hj0
  · rw [show e₁ (x l.castSucc) = 0 by rw [hj0, h₀]] at rl
    exact abs_le_of_moment_rows (m := 0) (sub_pos.2 hposl) (sub_pos.2 hposl) (hh l) (hh l)
      M.coe_nonneg (by simpa using rl) rl (hj _) (hj _)
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 hj0
  obtain ⟨_, Hk⟩ := he k
  have rk := Hk.moment_row_right (hx k.castSucc_lt_succ)
  rw [hk] at rk
  exact abs_le_of_moment_rows (sub_pos.2 (hk ▸ hx k.castSucc_lt_succ)) (sub_pos.2 hposl)
    (hk ▸ hh k) (hh l) M.coe_nonneg rk rl (hj _) (hj _)

end Breakpoints

/-! ### Error of complete cubic spline interpolation -/

section Error

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {f s : ℝ → ℝ} {L h : ℝ}

/-- The error of cubic Hermite interpolation for the difference of a function `f` and a cubic
polynomial that agrees with `f` at the end points. -/
private lemma abs_sub_sub_eval_hermiteCubic_le {a b M t : ℝ} {p : ℝ[X]} (hab : a < b)
    (hf : ContDiffOn ℝ 4 f (Icc a b)) (hp : p.natDegree ≤ 3) (ha : p.eval a = f a)
    (hb : p.eval b = f b) (hM : ∀ y ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) y| ≤ M)
    (ht : t ∈ Icc a b) :
    |f t - p.eval t - (hermiteCubic a b 0 (derivWithin f (Icc a b) a - p.derivative.eval a) 0
      (derivWithin f (Icc a b) b - p.derivative.eval b)).eval t| ≤ M * (b - a) ^ 4 / 384 := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hpc : ContDiff ℝ 4 fun y ↦ p.eval y := by simpa using p.contDiff_aeval (𝕜 := ℝ) 4
  have hd (r : ℝ) (hr : r ∈ Icc a b) : derivWithin (f - fun y ↦ p.eval y) (Icc a b) r =
      derivWithin f (Icc a b) r - p.derivative.eval r :=
    ((hf.differentiableOn (by norm_num) r hr).hasDerivWithinAt.sub
      (p.hasDerivAt r).hasDerivWithinAt).derivWithin (hu r hr)
  have key := abs_sub_eval_hermiteCubic_le (hf.sub hpc.contDiffOn) (M := M) (fun r hr ↦ by
    rw [← Pi.sub_def,
      iteratedDerivWithin_sub hr hu (hf r hr) hpc.contDiffAt.contDiffWithinAt,
      Polynomial.iteratedDerivWithin _ _ hu hr,
      iterate_derivative_eq_zero (hp.trans_lt (by norm_num)), eval_zero, sub_zero]
    exact hM r hr) ht
  rw [← Pi.sub_def, hd a (left_mem_Icc.2 hab.le),
    hd b (right_mem_Icc.2 hab.le)] at key
  simpa only [Pi.sub_apply, ha, hb, sub_self] using key

/-- On each piece the error of an interpolating cubic spline has the properties collected in
`IsPieceError`. -/
private lemma IsCubicSpline.exists_isPieceError {M : ℝ≥0} (hs : IsCubicSpline x s)
    (hx : StrictMono x) (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hM : ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) y| ≤ M)
    (hfs : ∀ i, s (x i) = f (x i)) (i : Fin n) :
    ∃ e₃ : ℝ → ℝ, IsPieceError M (x i.castSucc) (x i.succ) (fun y ↦ f y - s y)
      (fun y ↦ derivWithin f (Icc (x 0) (x (Fin.last n))) y -
        derivWithin s (Icc (x 0) (x (Fin.last n))) y)
      (fun y ↦ iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) y -
        iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) y) e₃ ∧
      ∀ y ∈ Ioo (x i.castSucc) (x i.succ),
        e₃ y = iteratedDerivWithin 3 f (Icc (x 0) (x (Fin.last n))) y - iteratedDeriv 3 s y := by
  set I := Icc (x 0) (x (Fin.last n))
  set J := Icc (x i.castSucc) (x i.succ)
  obtain ⟨p, hp, hsp⟩ := hs.exists_eq_eval i
  have hJI : J ⊆ I := hx.monotone.Icc_castSucc_succ_subset i
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (hx.zero_lt_last (Nat.zero_lt_of_lt i.isLt))
  have hd {k : ℕ} (hk : k < 4) (r : ℝ) (hr : r ∈ J) :
      HasDerivWithinAt (fun y ↦ iteratedDerivWithin k f I y - (derivative^[k] p).eval y)
        (iteratedDerivWithin (k + 1) f I r - (derivative^[k + 1] p).eval r) J r := by
    rw [iteratedDerivWithin_succ, Function.iterate_succ_apply']
    exact ((hf.differentiableOn_iteratedDerivWithin (mod_cast hk) huI r
      (hJI hr)).hasDerivWithinAt.mono hJI).fun_sub (Polynomial.hasDerivAt _ r).hasDerivWithinAt
  have hs₁ : EqOn (derivWithin s I) (fun y ↦ p.derivative.eval y) J := hs.eqOn_derivWithin hx i hsp
  have hs₂ : EqOn (iteratedDerivWithin 2 s I) (fun y ↦ p.derivative.derivative.eval y) J :=
    hs.eqOn_iteratedDerivWithin_two hx i hsp
  refine ⟨fun y ↦ iteratedDerivWithin 3 f I y - (derivative^[3] p).eval y,
    ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, ?_, by simp [hfs], by simp [hfs],
      fun t ht ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rw [hs₁ hr]
    have := hd (k := 0) (by norm_num) r hr
    simp only [iteratedDerivWithin_zero, zero_add, iteratedDerivWithin_one,
      Function.iterate_zero_apply, Function.iterate_one] at this
    exact this.congr (fun y hy ↦ by rw [hsp y hy]) (by rw [hsp r hr])
  · rw [hs₂ hr]
    have := hd (k := 1) (by norm_num) r hr
    simp only [iteratedDerivWithin_one, Function.iterate_one] at this
    exact this.congr (fun y hy ↦ by rw [hs₁ hy]) (by rw [hs₁ hr])
  · have := hd (k := 2) (by norm_num) r hr
    have h₂ : derivative^[2] p = p.derivative.derivative := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
    simp only [h₂] at this
    exact this.congr (fun y hy ↦ by rw [hs₂ hy]) (by rw [hs₂ hr])
  · refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (hd (k := 3) (by norm_num)) fun r hr ↦ ?_
    rw [iterate_derivative_eq_zero (by omega), eval_zero, sub_zero, ← NNReal.coe_le_coe,
      coe_nnNorm, Real.norm_eq_abs]
    exact hM r (hJI hr)
  · have huJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (hx i.castSucc_lt_succ)
    have hJ (r : ℝ) (hr : r ∈ J) : derivWithin f J r = derivWithin f I r := by
      simpa using hf.iteratedDerivWithin_eq_of_subset (k := 1) (by norm_num) hJI huJ huI hr
    have ha := left_mem_Icc.2 (hx i.castSucc_lt_succ).le
    have hb := right_mem_Icc.2 (hx i.castSucc_lt_succ).le
    have key := abs_sub_sub_eval_hermiteCubic_le (hx i.castSucc_lt_succ) (hf.mono hJI) hp
      (by rw [← hsp _ ha, hfs]) (by rw [← hsp _ hb, hfs]) (fun r hr ↦ by
        rw [hf.iteratedDerivWithin_eq_of_subset le_rfl hJI huJ huI hr]
        exact hM r (hJI hr)) ht
    rw [hJ _ ha, hJ _ hb, ← hsp _ ht] at key
    simpa only [hs₁ ha, hs₁ hb] using key
  · have hev : s =ᶠ[𝓝 y] fun z ↦ p.eval z := by
      filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz using hsp z hz
    rw [Filter.EventuallyEq.iteratedDeriv_eq 3 hev, Polynomial.iteratedDeriv]

/-- **The error bounds of Hall and Meyer.** Let `s` be the complete cubic spline interpolant of a
function `f` of class `C⁴` on `[x 0, x n]`, on at least two breakpoints with steps at most `h`. If
the fourth derivative of `f` is at most `L` in absolute value, then
`|f - s| ≤ (5 / 384) L h⁴`, `|f' - s'| ≤ (1 / 24) L h³` and `|f'' - s''| ≤ (3 / 8) L h²` on
`[x 0, x n]`. -/
theorem IsCubicSpline.abs_iteratedDerivWithin_sub_le_hallMeyerConst (hs : IsCubicSpline x s)
    (hx : StrictMono x) (hn : 0 < n) (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hL : ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) y| ≤ L)
    (hh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h) (hfs : ∀ i, s (x i) = f (x i))
    (hend : (EndCondition.complete (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0))
      (derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)))).Holds
        (x 0) (x (Fin.last n)) s)
    {k : ℕ} (hk : k ≤ 2) {y : ℝ} (hy : y ∈ Icc (x 0) (x (Fin.last n))) :
    |iteratedDerivWithin k f (Icc (x 0) (x (Fin.last n))) y -
      iteratedDerivWithin k s (Icc (x 0) (x (Fin.last n))) y| ≤
        hallMeyerConst k * L * h ^ (4 - k) := by
  lift L to ℝ≥0 using (abs_nonneg _).trans (hL y hy)
  choose e₃ he _ using hs.exists_isPieceError hx hf hL hfs
  obtain ⟨hend₀, hend₁⟩ := EndCondition.holds_complete.1 hend
  obtain ⟨i, hi⟩ := exists_mem_Icc_castSucc_succ x hn.ne' hy
  have hpos := hx i.castSucc_lt_succ
  have hh0 : 0 ≤ h := (sub_pos.2 hpos).le.trans (hh i)
  have hslope := abs_slope_breakpoint_le hx hh (fun i ↦ ⟨_, he i⟩) (sub_eq_zero.2 hend₀.symm)
    (sub_eq_zero.2 hend₁.symm) hh0
  have hmoment := abs_moment_breakpoint_le hx hn hh (fun i ↦ ⟨_, he i⟩) (sub_eq_zero.2 hend₀.symm)
    (sub_eq_zero.2 hend₁.symm)
  have h₀₁ := (he i).abs_le_and_abs_le hpos (hh i) (hslope _) (hslope _) hi
  interval_cases k
  · simpa using h₀₁.1
  · simpa using h₀₁.2
  · simpa using ((he i).abs_le_and_abs_le' hpos (hh i) (hmoment _) (hmoment _) hi).1

/-- **The third derivative of the error of complete cubic spline interpolation.** In the interior
of a piece of length `d` it is at most `(d / 2 + h² / (2 d)) L`, for `L` a bound of `|f⁽⁴⁾|` and
`h` a bound of the steps. -/
theorem IsCubicSpline.abs_iteratedDerivWithin_three_sub_le (hs : IsCubicSpline x s)
    (hx : StrictMono x) (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hL : ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) y| ≤ L)
    (hh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h) (hfs : ∀ i, s (x i) = f (x i))
    (hend : (EndCondition.complete (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0))
      (derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)))).Holds
        (x 0) (x (Fin.last n)) s)
    {i : Fin n} {y : ℝ} (hy : y ∈ Ioo (x i.castSucc) (x i.succ)) :
    |iteratedDerivWithin 3 f (Icc (x 0) (x (Fin.last n))) y - iteratedDeriv 3 s y| ≤
      ((x i.succ - x i.castSucc) / 2 + h ^ 2 / (2 * (x i.succ - x i.castSucc))) * L := by
  lift L to ℝ≥0 using (abs_nonneg _).trans
    (hL y (hx.monotone.Icc_castSucc_succ_subset i (Ioo_subset_Icc_self hy)))
  choose e₃ he he₃ using hs.exists_isPieceError hx hf hL hfs
  obtain ⟨hend₀, hend₁⟩ := EndCondition.holds_complete.1 hend
  have hmoment := abs_moment_breakpoint_le hx (Nat.zero_lt_of_lt i.isLt) hh (fun i ↦ ⟨_, he i⟩)
    (sub_eq_zero.2 hend₀.symm) (sub_eq_zero.2 hend₁.symm)
  rw [← he₃ i y hy]
  exact ((he i).abs_le_and_abs_le' (hx i.castSucc_lt_succ) (hh i) (hmoment _) (hmoment _)
    (Ioo_subset_Icc_self hy)).2

/-- **The error bounds of Hall and Meyer on a mesh with bounded step ratio.** Let `s` be the
complete cubic spline interpolant of a function `f` of class `C⁴` on `[x 0, x n]`, `n ≥ 1`, and let
`|f⁽⁴⁾| ≤ L`. If every step is at most `h` and `h` is at most `K` times every step, then
`|f⁽ᵏ⁾ - s⁽ᵏ⁾| ≤ c k * L * h ^ (4 - k)` on `[x 0, x n]` for `k ≤ 2`, with `c = 5 / 384`, `1 / 24`,
`3 / 8`, and `|f''' - s'''| ≤ (K + K⁻¹) / 2 * L * h` in the interior of every piece. The hypotheses
on the steps imply that the breakpoints are strictly increasing unless `[x 0, x n]` has at most one
point. -/
theorem completeSpline_error_le_hallMeyer {K : ℝ} (hn : 0 < n)
    (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hL : ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) y| ≤ L)
    (hh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (hK : ∀ i : Fin n, h ≤ K * (x i.succ - x i.castSucc))
    (hs : IsCubicSpline x s) (hfs : ∀ i, s (x i) = f (x i))
    (hend : (EndCondition.complete (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0))
      (derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)))).Holds
        (x 0) (x (Fin.last n)) s) :
    (∀ k ≤ 2, ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin k f (Icc (x 0) (x (Fin.last n))) y -
        iteratedDerivWithin k s (Icc (x 0) (x (Fin.last n))) y| ≤
          hallMeyerConst k * L * h ^ (4 - k)) ∧
    ∀ i : Fin n, ∀ y ∈ Ioo (x i.castSucc) (x i.succ),
      |iteratedDerivWithin 3 f (Icc (x 0) (x (Fin.last n))) y - iteratedDeriv 3 s y| ≤
        (K + K⁻¹) / 2 * L * h := by
  by_cases hpos : ∃ i : Fin n, 0 < x i.succ - x i.castSucc
  · obtain ⟨i₀, hi₀⟩ := hpos
    have hh0 : 0 < h := hi₀.trans_le (hh i₀)
    have hK0 : 0 < K := (pos_iff_pos_of_mul_pos (hh0.trans_le (hK i₀))).2 hi₀
    have hx : StrictMono x := Fin.strictMono_iff_lt_succ.2 fun i ↦
      sub_pos.1 ((pos_iff_pos_of_mul_pos (hh0.trans_le (hK i))).1 hK0)
    refine ⟨fun k hk y hy ↦ hs.abs_iteratedDerivWithin_sub_le_hallMeyerConst hx hn hf hL hh hfs
      hend hk hy, fun i y hy ↦ (hs.abs_iteratedDerivWithin_three_sub_le hx hf hL hh hfs hend
        hy).trans ?_⟩
    have hL0 : 0 ≤ L := (abs_nonneg _).trans
      (hL y (hx.monotone.Icc_castSucc_succ_subset i (Ioo_subset_Icc_self hy)))
    rw [mul_right_comm _ L h]
    refine mul_le_mul_of_nonneg_right ?_ hL0
    -- With `d` the length of the piece this is `(K d - h) (h - d / K) ≥ 0`.
    have hd : 0 < x i.succ - x i.castSucc := sub_pos.2 (hx i.castSucc_lt_succ)
    have h₁ := hh i
    have h₂ := hK i
    set d := x i.succ - x i.castSucc
    have hK1 : 1 ≤ K := le_of_mul_le_mul_right (by linarith) hd
    have h₃ : 0 ≤ (K * d - h) * (K * h - d) :=
      mul_nonneg (sub_nonneg.2 h₂) (by nlinarith)
    rw [← sub_nonneg]
    have : (K + K⁻¹) / 2 * h - (d / 2 + h ^ 2 / (2 * d)) =
        (K * d - h) * (K * h - d) / (2 * K * d) := by
      field_simp
      ring
    rw [this]
    positivity
  · -- No step is positive, so `[x 0, x n]` has at most one point and all pieces are empty.
    push Not at hpos
    have hx : Antitone x := Fin.antitone_iff_succ_le.2 fun i ↦ sub_nonpos.1 (hpos i)
    refine ⟨fun k _ y hy ↦ ?_, fun i y hy ↦ absurd (hy.1.trans hy.2) (sub_nonpos.1 (hpos i)).not_gt⟩
    have hconst (j : Fin (n + 1)) : x j = y :=
      le_antisymm ((hx (Fin.zero_le j)).trans hy.1) (hy.2.trans (hx (Fin.le_last j)))
    have hh0 : 0 ≤ h := by simpa [hconst] using hh ⟨0, hn⟩
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL y hy)
    have hzero : iteratedDerivWithin k f (Icc (x 0) (x (Fin.last n))) y -
        iteratedDerivWithin k s (Icc (x 0) (x (Fin.last n))) y = 0 := by
      rw [hconst, hconst, Icc_self]
      cases k with
      | zero => simp [← hconst 0, hfs]
      | succ k => simp only [iteratedDerivWithin_succ_singleton, sub_self]
    rw [hzero, abs_zero]
    have := hallMeyerConst_pos k
    positivity

/-- **Error of complete cubic spline interpolation** (Stoer–Bulirsch, (2.4.3.3), p. 109).
Let `s` be a cubic spline on breakpoints
`x 0, …, x n`, `n ≥ 1`, interpolating a function `f` of class `C⁴` on `[x 0, x n]` with the
complete end conditions `s' = f'` at `x 0` and `x n`. If `|f⁽⁴⁾| ≤ L` on `[x 0, x n]`, every step
`x (i + 1) - x i` is at most `h` and `h ≤ K (x (i + 1) - x i)`, then
`|f⁽ᵏ⁾ - s⁽ᵏ⁾| ≤ 2 L h^(4 - k)` on `[x 0, x n]` for `k ≤ 2`, and `|f''' - s'''| ≤ 2 K L h` in the
interior of every piece. All derivatives of `f`, and those of `s` of order at most `2`, are taken
within `[x 0, x n]`. The breakpoints need not be assumed increasing: the conditions on the steps
force them to be strictly increasing unless no step is positive, and then `[x 0, x n]` has at most
one point and the bounds hold trivially. -/
theorem completeSpline_error_le_two (hn : 0 < n) {K : ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hL : ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) y| ≤ L)
    (hh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (hK : ∀ i : Fin n, h ≤ K * (x i.succ - x i.castSucc))
    (hs : IsCubicSpline x s) (hfs : ∀ i, s (x i) = f (x i))
    (hend : (EndCondition.complete (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0))
      (derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)))).Holds
        (x 0) (x (Fin.last n)) s) :
    (∀ k ≤ 2, ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin k f (Icc (x 0) (x (Fin.last n))) y -
        iteratedDerivWithin k s (Icc (x 0) (x (Fin.last n))) y| ≤ 2 * L * h ^ (4 - k)) ∧
    ∀ i : Fin n, ∀ y ∈ Ioo (x i.castSucc) (x i.succ),
      |iteratedDerivWithin 3 f (Icc (x 0) (x (Fin.last n))) y - iteratedDeriv 3 s y| ≤
        2 * K * L * h := by
  obtain ⟨h₁, h₂⟩ := completeSpline_error_le_hallMeyer hn hf hL hh hK hs hfs hend
  -- The sharper bounds already imply that the factors multiplying the constants are nonnegative.
  constructor
  · intro k hk y hy
    refine (h₁ k hk y hy).trans ?_
    have hnonneg := (abs_nonneg _).trans (h₁ k hk y hy)
    rw [mul_assoc] at hnonneg
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by interval_cases k <;> norm_num)
      (nonneg_of_mul_nonneg_right hnonneg (hallMeyerConst_pos k))
  · intro i y hy
    refine (h₂ i y hy).trans ?_
    have hd := sub_pos.2 (hy.1.trans hy.2)
    have hK1 : 1 ≤ K := le_of_mul_le_mul_right (by simpa using (hh i).trans (hK i)) hd
    have hK0 : 0 < K := zero_lt_one.trans_le hK1
    have hnonneg := (abs_nonneg _).trans (h₂ i y hy)
    rw [mul_assoc] at hnonneg
    rw [mul_assoc, mul_assoc (2 * K)]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_le_one_of_one_le₀ hK1])
      (nonneg_of_mul_nonneg_right hnonneg (div_pos (add_pos hK0 (inv_pos.mpr hK0)) zero_lt_two))

end Error

/-! ### Convergence -/

section Convergence

variable {a b : ℝ} {f : ℝ → ℝ} {ι : Type*} {l : Filter ι} {N : ι → ℕ}
  {x : ∀ j, Fin (N j + 1) → ℝ} {s : ι → ℝ → ℝ} {h : ι → ℝ}

/-- **Convergence of complete cubic spline interpolation.** Let `s j` be the complete cubic spline
interpolants of a function `f` of class `C⁴` on `[a, b]`, on breakpoints with steps at most `h j`.
If `h j → 0`, then `s j` and its first two derivatives converge to those of `f` uniformly on
`[a, b]`. No bound on the ratios of the steps is needed. -/
theorem tendstoUniformlyOn_iteratedDerivWithin_completeSpline
    (hf : ContDiffOn ℝ 4 f (Icc a b)) (hx : ∀ j, StrictMono (x j)) (ha : ∀ j, x j 0 = a)
    (hb : ∀ j, x j (Fin.last (N j)) = b)
    (hh : ∀ j, ∀ i : Fin (N j), x j i.succ - x j i.castSucc ≤ h j) (hlim : Tendsto h l (𝓝 0))
    (hs : ∀ j, IsCubicSpline (x j) (s j)) (hfs : ∀ j i, s j (x j i) = f (x j i))
    (hend : ∀ j, (EndCondition.complete (derivWithin f (Icc a b) a)
      (derivWithin f (Icc a b) b)).Holds a b (s j)) {k : ℕ} (hk : k ≤ 2) :
    TendstoUniformlyOn (fun j ↦ iteratedDerivWithin k (s j) (Icc a b))
      (iteratedDerivWithin k f (Icc a b)) l (Icc a b) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedDerivWithin_Icc (k := 4) (mod_cast le_rfl))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim' : Tendsto (fun j ↦ hallMeyerConst k * L * h j ^ (4 - k)) l (𝓝 0) := by
    simpa [show 4 - k ≠ 0 by omega] using (hlim.pow (4 - k)).const_mul (hallMeyerConst k * L)
  filter_upwards [hlim'.eventually_lt_const hε] with j hj y hy
  rw [Real.dist_eq]
  rcases Nat.eq_zero_or_pos (N j) with hN | hN
  · -- There is only one breakpoint, and `[a, b]` is a point.
    have hlast : Fin.last (N j) = 0 := Fin.ext (by simpa using hN)
    have hab : a = b := by rw [← ha j, ← hb j, hlast]
    subst hab
    obtain rfl : y = a := by simpa using hy
    rw [Icc_self]
    cases k with
    | zero =>
      have := hfs j 0
      rw [ha j] at this
      simpa [this] using hε
    | succ k => simpa only [iteratedDerivWithin_succ_singleton, sub_self, abs_zero] using hε
  · have key := (hs j).abs_iteratedDerivWithin_sub_le_hallMeyerConst (f := f) (L := L) (h := h j)
      (k := k) (y := y) (hx j) hN
    rw [ha j, hb j] at key
    exact (key hf hL (hh j) (hfs j) (hend j) hk hy).trans_lt hj

/-- **Convergence of the third derivative in complete cubic spline interpolation.** Let `s j` be
the complete cubic spline interpolants of a function `f` of class `C⁴` on `[a, b]`, on breakpoints
with steps at most `h j`. If `h j → 0` and `h j` is at most `K` times every step, then `s j'''`
converges to `f'''` uniformly on the union of the interiors of the pieces. -/
theorem eventually_abs_iteratedDerivWithin_three_sub_completeSpline_lt {K : ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc a b)) (ha : ∀ j, x j 0 = a)
    (hb : ∀ j, x j (Fin.last (N j)) = b)
    (hh : ∀ j, ∀ i : Fin (N j), x j i.succ - x j i.castSucc ≤ h j)
    (hK : ∀ j, ∀ i : Fin (N j), h j ≤ K * (x j i.succ - x j i.castSucc))
    (hlim : Tendsto h l (𝓝 0)) (hs : ∀ j, IsCubicSpline (x j) (s j))
    (hfs : ∀ j i, s j (x j i) = f (x j i))
    (hend : ∀ j, (EndCondition.complete (derivWithin f (Icc a b) a)
      (derivWithin f (Icc a b) b)).Holds a b (s j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ i : Fin (N j), ∀ y ∈ Ioo (x j i.castSucc) (x j i.succ),
      |iteratedDerivWithin 3 f (Icc a b) y - iteratedDeriv 3 (s j) y| < ε := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedDerivWithin_Icc (k := 4) (mod_cast le_rfl))
  have hlim' : Tendsto (fun j ↦ (K + K⁻¹) / 2 * L * h j) l (𝓝 0) := by
    simpa using hlim.const_mul ((K + K⁻¹) / 2 * L)
  filter_upwards [hlim'.eventually_lt_const hε] with j hj i y hy
  have key := completeSpline_error_le_hallMeyer (x := x j) (f := f) (s := s j) (L := L)
    (h := h j) (K := K) (Nat.zero_lt_of_lt i.isLt)
  rw [ha j, hb j] at key
  exact ((key hf hL (hh j) (hK j) (hs j) (hfs j) (hend j)).2 i y hy).trans_lt hj

end Convergence

end TauCeti
