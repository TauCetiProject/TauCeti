/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Matrix.Determinant.TaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.Schwarz
import TauCeti.Analysis.Matrix.DeterminantBound

/-!
# Laurent's bound for interpolation determinants

An interpolation determinant is `Δ = det (φᵢⱼ (1))`, where `φᵢⱼ (x)` is, for instance, the
derivative of order `σⱼ` of a function `fᵢ` at `x ζⱼ`. Following M. Laurent, view `Δ` as the value
at `x = 1` of the holomorphic function `Ψ (x) = det (φᵢⱼ (x))`. Multiplying column `j` by `x ^ σⱼ`
gives `Φ (x) = x ^ (∑ σ) Ψ (x) = det (x ^ σⱼ φᵢⱼ (x))`. If, for every `k`, the matrix of the
Taylor coefficients of order `k` at `0` of the entries `x ^ σⱼ φᵢⱼ (x)` has rank at most `h`, then
`Φ` vanishes at `0` to order at least `Θ = ∑ i < L, i / h`, where `L` is the size of the matrix
(`TauCeti.le_analyticOrderAt_det_of_rank_taylorCoeff_le`); recall that
`L (L - h) ≤ 2 h Θ` (`Finset.mul_sub_le_two_mul_mul_sum_range_div`). Schwarz's lemma on the disc
of radius `ρ > 1` then gives

`ρ ^ Θ |Δ| ≤ L! ρ ^ (∑ σ) ∏ⱼ Mⱼ`

when `|φᵢⱼ| ≤ Mⱼ` on that disc (`TauCeti.pow_mul_norm_det_le_of_rank_taylorCoeff_le`). This is the
determinant order estimate with derivative loss: the derivatives lower the order of vanishing of
`Ψ` from `Θ` to `Θ - ∑ σ`, by at most `L` times the largest derivative order.

The classical case is that of one variable, with `h = 1`
(`TauCeti.pow_mul_norm_det_iteratedDeriv_le`). For functions `fᵢ` analytic near the closed disc
of radius `ρ r`, points `ζⱼ` with `|ζⱼ| ≤ r` and derivative orders `σⱼ`, if `|fᵢ ^ (σⱼ)| ≤ Mⱼ` on
that disc, then

`ρ ^ (L (L - 1) / 2) |det (fᵢ ^ (σⱼ) (ζⱼ))| ≤ L! ρ ^ (∑ σ) ∏ⱼ Mⱼ`.

Indeed, the Taylor coefficient of order `k` of `x ^ σⱼ fᵢ ^ (σⱼ) (ζⱼ x)` is
`fᵢ ^ (k) (0) ζⱼ ^ (k - σⱼ) / (k - σⱼ)!` for `σⱼ ≤ k` and `0` otherwise, so the coefficient
matrix of order `k` is a product of a column and a row and has rank at most one.

For functions `fᵢ` of several variables, points `ζⱼ` and derivatives `∂ ^ σⱼ` in a fixed direction,
take `φᵢⱼ (x) = (∂ ^ σⱼ fᵢ) (x ζⱼ)`. The Taylor coefficient of order `k` of `x ^ σⱼ φᵢⱼ (x)` is
then `(∂ ^ σⱼ Pᵢₖ) (ζⱼ)`, where `Pᵢₖ` is the homogeneous part of degree `k` of `fᵢ`, so `h` may be
any bound for the dimension of the space spanned by `P₁ₖ, …, P_Lₖ`. This is the situation of
the interpolation determinants in Waldschmidt's lower bound for linear forms in logarithms, where
the bound is combined with Laurent's expansion of a perturbed determinant
(`Matrix.norm_det_add_smul_le_of_sq`).

## Main results

* `TauCeti.pow_mul_norm_det_le_of_rank_taylorCoeff_le`: Laurent's bound when the Taylor coefficient
  matrices of order `k` of the entries `x ^ σⱼ φᵢⱼ (x)` have rank at most `h`.
* `TauCeti.pow_mul_norm_det_iteratedDeriv_le`: Laurent's bound for the determinant of derivatives
  `fᵢ ^ (σⱼ) (ζⱼ)` of analytic functions of one variable.

## References

* M. Laurent, *Linear forms in two logarithms and interpolation determinants*, Acta Arith. 66
  (1994), 181–199.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §9.2.2.
-/

public section

open Finset Matrix Metric

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Laurent's bound for interpolation determinants.** Let `φ` be a matrix of functions
holomorphic on the disc of radius `ρ > 1` about `0`, with column `j` bounded by `M j` there, and
let `σ` assign an order to every column. If for every `k` the matrix of the Taylor coefficients of
order `k` at `0` of the entries `x ^ σⱼ φᵢⱼ (x)` has rank at most `h`, then
`ρ ^ Θ ‖det (φ 1)‖ ≤ L! ρ ^ (∑ σ) ∏ⱼ M j`, where `L` is the size of the matrix and
`Θ = ∑ i ∈ range L, i / h`. -/
theorem pow_mul_norm_det_le_of_rank_taylorCoeff_le {φ : ℂ → Matrix n n ℂ} {ρ : ℝ}
    (hφ : ∀ i j, DifferentiableOn ℂ (fun z ↦ φ z i j) (ball 0 ρ)) (σ : n → ℕ) {h : ℕ}
    (hrank : ∀ k, (taylorCoeff (fun z ↦ of fun i j ↦ z ^ σ j * φ z i j) 0 k).rank ≤ h)
    (hρ : 1 < ρ) {M : n → ℝ} (hM : ∀ z ∈ ball (0 : ℂ) ρ, ∀ i j, ‖φ z i j‖ ≤ M j) :
    ρ ^ (∑ i ∈ range (Fintype.card n), i / h) * ‖(φ 1).det‖ ≤
      (Fintype.card n).factorial * ρ ^ (∑ j, σ j) * ∏ j, M j := by
  have hΦd (i j : n) : DifferentiableOn ℂ (fun z ↦ z ^ σ j * φ z i j) (ball 0 ρ) :=
    (differentiableOn_pow (σ j)).mul (hφ i j)
  have hΦa (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (i j : n) :
      AnalyticAt ℂ (fun z ↦ (of fun i j ↦ z ^ σ j * φ z i j : Matrix n n ℂ) i j) z :=
    (hΦd i j).analyticAt (isOpen_ball.mem_nhds hz)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (by linarith)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ
  -- `Φ = det (x ^ σⱼ φᵢⱼ)` vanishes to order `Θ` at `0` and is at most `L! ρ ^ (∑ σ) ∏ⱼ M j`.
  have hord := le_analyticOrderAt_det_of_rank_taylorCoeff_le (hΦa 0 h0) hrank
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ (of fun i j ↦ z ^ σ j * φ z i j : Matrix n n ℂ).det) (ball 0 ρ) := fun z hz ↦
    (AnalyticAt.matrix_det (hΦa z hz)).differentiableAt.differentiableWithinAt
  have hbound (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) :
      ‖(of fun i j ↦ z ^ σ j * φ z i j : Matrix n n ℂ).det‖ ≤
        (Fintype.card n).factorial * ∏ j, (ρ ^ σ j * M j) := by
    rw [← det_transpose]
    refine norm_det_le_factorial_prod _ fun j i ↦ ?_
    rw [transpose_apply, of_apply, norm_mul, norm_pow]
    have hzρ : ‖z‖ ≤ ρ := (mem_ball_zero_iff.1 hz).le
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hzρ _) (hM z hz i j) (norm_nonneg _)
      (pow_nonneg (by linarith) _)
  have hschwarz := Complex.norm_le_mul_div_pow_of_le_analyticOrderAt hdiff hbound hord h1
  have hΦ1 : (of fun i j ↦ (1 : ℂ) ^ σ j * φ 1 i j : Matrix n n ℂ) = φ 1 := by
    ext i j
    simp
  rw [hΦ1, prod_mul_distrib, prod_pow_eq_pow_sum, sub_zero, norm_one] at hschwarz
  set Θ := ∑ i ∈ range (Fintype.card n), i / h
  have hρΘ : 0 < ρ ^ Θ := pow_pos (by linarith) Θ
  -- Multiply the Schwarz bound `‖Δ‖ ≤ L! ρ ^ (∑ σ) ∏ⱼ M j (1 / ρ) ^ Θ` by `ρ ^ Θ`.
  calc ρ ^ Θ * ‖(φ 1).det‖
      ≤ ρ ^ Θ * ((Fintype.card n).factorial * (ρ ^ (∑ j, σ j) * ∏ j, M j) * (1 / ρ) ^ Θ) :=
        mul_le_mul_of_nonneg_left hschwarz hρΘ.le
    _ = (Fintype.card n).factorial * ρ ^ (∑ j, σ j) * ∏ j, M j := by
        rw [div_pow, one_pow]
        field_simp

/-- The Taylor coefficient of order `k` at `0` of `x ^ σ * f ^ (σ) (ζ x)`, for `f` analytic at
`0`, is `f ^ (k) (0)` times a factor `ζ ^ (k - σ) / (k - σ)!` (or `0` if `k < σ`) that does not
depend on `f`. -/
private theorem coeff_taylorSeries_pow_mul_iteratedDeriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (σ : ℕ) (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (taylorSeries (fun z ↦ z ^ σ * iteratedDeriv σ f (ζ * z)) 0) =
      iteratedDeriv k f 0 *
        if σ ≤ k then ζ ^ (k - σ) / ((k - σ).factorial : ℂ) else 0 := by
  have hd : AnalyticAt ℂ (iteratedDeriv σ f) 0 := by
    simpa only [iteratedDeriv_eq_iterate] using hf.iterated_deriv σ
  have hd' : AnalyticAt ℂ (iteratedDeriv σ f) (ζ * 0) := by simpa using hd
  have hg : AnalyticAt ℂ (fun z ↦ iteratedDeriv σ f (ζ * z)) 0 :=
    hd'.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ z ^ σ) 0 := analyticAt_id.pow σ
  rw [show (fun z ↦ z ^ σ * iteratedDeriv σ f (ζ * z)) =
      (fun z : ℂ ↦ z ^ σ) * fun z ↦ iteratedDeriv σ f (ζ * z) from rfl,
    taylorSeries_mul hpow hg, taylorSeries_pow_id, taylorSeries_comp_mul_left_zero hd,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hσ
  · rw [PowerSeries.coeff_rescale, hd.coeff_taylorSeries_eq_iteratedDeriv_div,
      iteratedDeriv_iteratedDeriv, Nat.sub_add_cancel hσ]
    ring
  · simp

/-- **Laurent's bound for a determinant of derivatives.** Let `ζ₁, …, ζ_L` be points with
`‖ζⱼ‖ ≤ r`, `σ₁, …, σ_L` derivative orders, `ρ ≥ 1`, and `f₁, …, f_L` functions of one variable
analytic on a neighbourhood of the closed disc of radius `ρ r`. If `‖fᵢ ^ (σⱼ) (w)‖ ≤ M j`
whenever `‖w‖ ≤ ρ r`, then `ρ ^ (L (L - 1) / 2) ‖det (fᵢ ^ (σⱼ) (ζⱼ))‖ ≤ L! ρ ^ (∑ σ) ∏ⱼ M j`. -/
theorem pow_mul_norm_det_iteratedDeriv_le {f : n → ℂ → ℂ} (σ : n → ℕ) (ζ : n → ℂ) {r ρ : ℝ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall 0 (ρ * r))) (hζ : ∀ j, ‖ζ j‖ ≤ r) (hρ : 1 ≤ ρ)
    {M : n → ℝ} (hM : ∀ i j w, ‖w‖ ≤ ρ * r → ‖iteratedDeriv (σ j) (f i) w‖ ≤ M j) :
    ρ ^ (Fintype.card n * (Fintype.card n - 1) / 2) *
        ‖(of fun i j ↦ iteratedDeriv (σ j) (f i) (ζ j)).det‖ ≤
      (Fintype.card n).factorial * ρ ^ (∑ j, σ j) * ∏ j, M j := by
  rcases hρ.lt_or_eq with hρ | rfl
  swap
  · -- For `ρ = 1` this is the factorial bound for the determinant.
    simp only [one_pow, one_mul, mul_one]
    rw [← det_transpose]
    exact norm_det_le_factorial_prod _ fun j i ↦ hM i j _ (by simpa using hζ j)
  -- On the disc of radius `ρ`, the points `ζⱼ z` stay in the closed disc of radius `ρ r`.
  have hmem (j : n) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) : ζ j * z ∈ closedBall (0 : ℂ) (ρ * r) := by
    rw [mem_closedBall_zero_iff, norm_mul, mul_comm ρ]
    exact mul_le_mul (hζ j) (mem_ball_zero_iff.1 hz).le (norm_nonneg z)
      ((norm_nonneg _).trans (hζ j))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (by linarith)
  -- The coefficient matrix of order `k` is the product of a column and a row.
  have hrank (k : ℕ) : (taylorCoeff (fun z ↦ of fun i j ↦
      z ^ σ j * iteratedDeriv (σ j) (f i) (ζ j * z)) 0 k).rank ≤ 1 := by
    convert rank_vecMulVec_le (fun i ↦ iteratedDeriv k (f i) 0)
      (fun j ↦ if σ j ≤ k then ζ j ^ (k - σ j) / ((k - σ j).factorial : ℂ) else 0) using 2
    ext i j
    rw [taylorCoeff_apply, vecMulVec_apply]
    simp only [of_apply]
    exact coeff_taylorSeries_pow_mul_iteratedDeriv (hf i 0 (by simpa using hmem j 0 h0)) (σ j)
      (ζ j) k
  have hdiff (i j : n) : DifferentiableOn ℂ (fun z ↦ iteratedDeriv (σ j) (f i) (ζ j * z))
      (ball 0 ρ) := fun z hz ↦ by
    have hD : AnalyticAt ℂ (iteratedDeriv (σ j) (f i)) (ζ j * z) := by
      simpa only [iteratedDeriv_eq_iterate] using (hf i).iterated_deriv (σ j) _ (hmem j z hz)
    exact (hD.differentiableAt.comp z (differentiableAt_id.const_mul (ζ j))).differentiableWithinAt
  have h := pow_mul_norm_det_le_of_rank_taylorCoeff_le
    (φ := fun z ↦ of fun i j ↦ iteratedDeriv (σ j) (f i) (ζ j * z))
    (by simpa only [of_apply] using hdiff) σ (by simpa only [of_apply] using hrank) hρ
    fun z hz i j ↦ hM i j _ (mem_closedBall_zero_iff.1 (hmem j z hz))
  simpa only [Nat.div_one, ← sum_range_id, of_apply, mul_one] using h

end TauCeti
