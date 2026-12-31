/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Approximation.Rational.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.CircleNormSq

/-!
# The upper half of Meinardus's asymptotics for `eˣ` on `[-1, 1]`

Meinardus conjectured, and Braess proved, that the error `E_mn(eˣ)` of best uniform approximation
of `eˣ` on `[-1, 1]` by real rational functions of type `(m, n)` satisfies

`E_mn(eˣ) ∼ m! n! / (2^(m + n) (m + n)! (m + n + 1)!)` as `m + n → ∞`.

This file proves the upper half with an explicit relative error: for `m + n ≥ 8`,

`E_mn(eˣ) ≤ e^(10 / (m + n)) m! n! / (2^(m + n) (m + n)! (m + n + 1)!)`.

## The approximant

Write `N = m + n`, `μ = (n + 1) / (N + 2)`, `ν = n / N`, and let `p / q` be the `[m/n]` Padé
approximant of `eᶻ`. Following Braess, shift its centre to the real point
`z₀ = (1 + μ + ν) / (4 (N + 1))` and put `r(z) = e^z₀ p(z - z₀) / q(z - z₀)`. For `x ∈ [-1, 1]` let
`z = e^{iθ} / 2` with `x = cos θ`, so that `x = 2 Re z` and `eˣ = |e^z|²`. Newman's observation is
that `u(x) = |r(z)|²` is a real rational function of `x` of type `(m, n)`
(`Polynomial.exists_natDegree_le_and_eval_cos_eq_norm_aeval_sq`), and
`|eˣ - u(x)| ≤ |e^z - r(z)| (2 |e^z| + |e^z - r(z)|)`.

## The estimate

Perron's remainder gives, with `w = z - z₀`,
`e^z - r(z) = e^z₀ (-1)ⁿ w^(N + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^(u w) du / (N! q(w))`. Up to relative errors
of order `1 / N`, the integral is `B e^(μ w)` with `B = n! m! / (N + 1)!` and `q(w)` is `e^(-ν w)`
(`TauCeti.norm_integral_pow_mul_one_sub_pow_mul_exp_sub_le`,
`TauCeti.norm_eval_padeDen_sub_exp_le`), and
`|w|^(N + 1) ≤ 2^(-(N + 1)) e^((N + 1) (2 z₀² - 4 z₀ Re z))`. The shift `z₀` is chosen so that the
real part `Re z` drops out of the exponent: then `e^(Re z) |e^z - r(z)|` is at most
`e^(O(1 / N)) B / (2^(N + 1) N!)` on the whole circle, and `2 B / (2^(N + 1) N!)` is the asymptotic
constant.

## Main statements

* `TauCeti.infDist_exp_rationalSet_le`: for `m + n ≥ 8`,
  `E_mn(eˣ) ≤ e^(10 / (m + n)) m! n! / (2^(m + n) (m + n)! (m + n + 1)!)`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5A, Theorem 5.1 and Lemma 5.2, pp. 138–140.
* D. Braess, *On the conjecture of Meinardus on rational approximation of eˣ, II*, J. Approx.
  Theory 40 (1984), 375–379.
-/

public section

noncomputable section

open Complex Finset Polynomial Set
open scoped Nat

namespace TauCeti

/-! ### The estimate on the circle `|z| = 1 / 2` -/

/-- On the circle `|z| = 1 / 2`, with `w = z - z₀`, `|w|^(N + 1)` is at most
`2^(-(N + 1)) e^((N + 1) (2 z₀² - 4 z₀ Re z))`. -/
private theorem norm_sub_pow_le {z : ℂ} (hz : ‖z‖ = 1 / 2) (z₀ : ℝ) (k : ℕ) :
    ‖z - z₀‖ ^ k ≤ (1 / 2) ^ k * Real.exp (k * (2 * z₀ ^ 2 - 4 * z₀ * z.re)) := by
  have hsq : ‖z - z₀‖ ^ 2 = 1 / 4 * (1 + (4 * z₀ ^ 2 - 8 * z₀ * z.re)) := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    linear_combination (-1 : ℝ) * h
  have h₀ : 0 ≤ 1 + (4 * z₀ ^ 2 - 8 * z₀ * z.re) := by nlinarith [sq_nonneg ‖z - z₀‖]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖z - z₀‖ ^ k) ^ 2 = (1 / 4) ^ k * (1 + (4 * z₀ ^ 2 - 8 * z₀ * z.re)) ^ k := by
        rw [← pow_mul, mul_comm k, pow_mul, hsq, mul_pow]
    _ ≤ (1 / 4) ^ k * Real.exp (4 * z₀ ^ 2 - 8 * z₀ * z.re) ^ k := by
        gcongr
        linarith [Real.add_one_le_exp (4 * z₀ ^ 2 - 8 * z₀ * z.re)]
    _ = ((1 / 2) ^ k * Real.exp (k * (2 * z₀ ^ 2 - 4 * z₀ * z.re))) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_comm k 2,
          pow_mul]
        congr 1
        · norm_num
        · congr 1
          push_cast
          ring

/-- For `|w| ≤ 1` the Padé denominator is bounded below:
`|q(w)| ≥ e^(-ν Re w) (1 - e² / (2 N))` with `N = m + n` and `ν = n / N`. -/
private theorem exp_mul_le_norm_eval_padeDen (m n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Real.exp (-(n / (m + n) * w.re)) * (1 - Real.exp 1 ^ 2 / (2 * (m + n))) ≤
      ‖(padeDen m n).eval w‖ := by
  set ν : ℝ := n / (m + n)
  have hν₀ : 0 ≤ ν := by positivity
  have hν₁ : ν ≤ 1 :=
    div_le_one_of_le₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) (by positivity)
  have hνw : Real.exp (-1) ≤ Real.exp (-(ν * w.re)) := by
    have := abs_le.1 ((abs_re_le_norm w).trans hw)
    gcongr
    nlinarith
  have hq := norm_eval_padeDen_sub_exp_le m n w
  have hnexp : ‖exp (-((ν : ℝ) : ℂ) * w)‖ = Real.exp (-(ν * w.re)) := by
    rw [norm_exp]
    simp
  have hε : ‖w‖ ^ 2 * Real.exp ‖w‖ / (2 * (m + n)) ≤ Real.exp 1 / (2 * (m + n)) := by
    gcongr
    calc ‖w‖ ^ 2 * Real.exp ‖w‖ ≤ 1 * Real.exp 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hw
      _ = Real.exp 1 := one_mul _
  have hee : Real.exp 1 = Real.exp (-1) * Real.exp 1 ^ 2 := by
    rw [sq, ← mul_assoc, ← Real.exp_add]
    norm_num
  have h₁ : Real.exp 1 / (2 * (m + n)) ≤
      Real.exp (-(ν * w.re)) * (Real.exp 1 ^ 2 / (2 * (m + n))) := by
    conv_lhs => rw [hee]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hνw (by positivity)
  have h₂ := norm_sub_norm_le (exp (-((ν : ℝ) : ℂ) * w)) (padeDen m n |>.eval w)
  rw [norm_sub_rev, hnexp] at h₂
  rw [mul_sub, mul_one]
  linarith

/-- For `|w| ≤ 1`, the remainder integral is at most `B e^(μ Re w) (1 + 1 / (4 (N + 3)))`, with
`B = n! m! / (N + 1)!`, `μ = (n + 1) / (N + 2)` and `N = m + n`. -/
private theorem norm_integral_pow_mul_one_sub_pow_mul_exp_le (m n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * exp (u * w)‖ ≤
      n ! * m ! / (m + n + 1)! * Real.exp ((n + 1) / (m + n + 2) * w.re) *
        (1 + 1 / (4 * (m + n + 3))) := by
  have h := norm_integral_pow_mul_one_sub_pow_mul_exp_sub_le m n hw
  set μ : ℝ := (n + 1) / (m + n + 2)
  set B : ℝ := n ! * m ! / (m + n + 1)!
  have hnexp : ‖((B : ℝ) : ℂ) * exp ((μ : ℂ) * w)‖ = B * Real.exp (μ * w.re) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_exp]
    simp
  have h₂ := norm_le_norm_add_norm_sub'
    (∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * exp (u * w)) ((B : ℂ) * exp (μ * w))
  rw [hnexp] at h₂
  have h₃ : B * Real.exp (μ * w.re) * ‖w‖ ^ 2 / (4 * (m + n + 3)) ≤
      B * Real.exp (μ * w.re) * (1 / (4 * (m + n + 3))) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hw)) (by positivity)
  nlinarith

/-- The shift `z₀` with `4 (N + 1) z₀ = 1 + μ + ν` lies in `[0, 3 / (4 (N + 1))]`. -/
private theorem shift_mem_Icc {m n : ℕ} {z₀ : ℝ}
    (hz₀ : 4 * (m + n + 1) * z₀ = 1 + (n + 1) / (m + n + 2) + n / (m + n)) :
    0 ≤ z₀ ∧ z₀ ≤ 3 / (4 * (m + n + 1)) := by
  have hμ₁ : ((n : ℝ) + 1) / (m + n + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hν₁ : (n : ℝ) / (m + n) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hpos : (0 : ℝ) < 4 * (m + n + 1) := by positivity
  refine ⟨(mul_nonneg_iff_of_pos_left hpos).1 (by rw [hz₀]; positivity), ?_⟩
  rw [le_div_iff₀ hpos]
  linarith

/-- The choice of the shift `z₀` cancels `x = Re z` in the exponential factors of the error: with
`Re w = x - z₀`,
`e^x e^z₀ e^((N + 1) (2 z₀² - 4 z₀ x)) e^(μ Re w) / e^(-ν Re w) ≤ e^(9 / (8 (N + 1)))`. -/
private theorem exp_mul_exp_shift_le {m n : ℕ} {z₀ : ℝ}
    (hz₀ : 4 * (m + n + 1) * z₀ = 1 + (n + 1) / (m + n + 2) + n / (m + n)) (x : ℝ) :
    Real.exp x * Real.exp z₀ * Real.exp (((m + n + 1 : ℕ) : ℝ) * (2 * z₀ ^ 2 - 4 * z₀ * x)) *
        Real.exp ((n + 1) / (m + n + 2) * (x - z₀)) / Real.exp (-(n / (m + n) * (x - z₀))) ≤
      Real.exp (9 / (8 * (m + n + 1))) := by
  have h₁ := (shift_mem_Icc hz₀).2
  have hμ₁ : ((n : ℝ) + 1) / (m + n + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hν₁ : (n : ℝ) / (m + n) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hμ₀ : (0 : ℝ) ≤ (n + 1) / (m + n + 2) := by positivity
  have hν₀ : (0 : ℝ) ≤ n / (m + n) := by positivity
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
  calc _ = z₀ * (3 - (n + 1) / (m + n + 2) - n / (m + n)) / 2 := by
        push_cast
        linear_combination (z₀ / 2 - x) * hz₀
    _ ≤ 3 / (4 * (m + n + 1)) * 3 / 2 := by
        gcongr <;> linarith
    _ = 9 / (8 * (m + n + 1)) := by field_simp; ring

/-- Perron's remainder for the shifted approximant: with `w = z - z₀` and `q(w) ≠ 0`,
`|e^z - e^z₀ p(w) / q(w)| = e^z₀ |w|^(N + 1) |∫₀¹ uⁿ (1 - u)ᵐ e^(u w) du| / (N! |q(w)|)`. -/
private theorem norm_exp_sub_exp_mul_eval_padeNum_div_eval_padeDen {m n : ℕ} (z₀ : ℝ) {z : ℂ}
    (hq : (padeDen m n).eval (z - z₀) ≠ 0) :
    ‖exp z - exp z₀ * (padeNum m n).eval (z - z₀) / (padeDen m n).eval (z - z₀)‖ =
      Real.exp z₀ * (‖z - z₀‖ ^ (m + n + 1) *
        ‖∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * exp (u * (z - z₀))‖) /
          ((m + n)! * ‖(padeDen m n).eval (z - z₀)‖) := by
  have h := factorial_mul_exp_mul_eval_padeDen_sub_eval_padeNum m n (z - z₀)
  have hz : exp z = exp z₀ * exp (z - z₀) := by rw [← exp_add]; ring_nf
  have hf : ((m + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hrem : exp z - exp z₀ * (padeNum m n).eval (z - z₀) / (padeDen m n).eval (z - z₀) =
      exp z₀ * ((-1) ^ n * (z - z₀) ^ (m + n + 1) *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * exp (u * (z - z₀))) /
          ((m + n)! * (padeDen m n).eval (z - z₀)) := by
    rw [← h, hz]
    field_simp
  rw [hrem, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, Complex.norm_exp_ofReal, Complex.norm_natCast]

/-- **The error of the shifted Padé approximant on the circle `|z| = 1 / 2`.** Let
`μ = (n + 1) / (N + 2)`, `ν = n / N` and `4 (N + 1) z₀ = 1 + μ + ν`, `N = m + n ≥ 8`. For
`|z| = 1 / 2` and `w = z - z₀`, the denominator `q(w)` does not vanish, and
`e^(Re z) |e^z - e^z₀ p(w) / q(w)|` is at most
`n! m! / (N! (N + 1)!) 2^(-(N + 1)) e^(9 / (8 (N + 1))) (1 + 1 / (4 (N + 3)))` divided by
`1 - e² / (2 N)`. -/
private theorem pade_shift_bound {m n : ℕ} (hN : 8 ≤ m + n) {z₀ : ℝ}
    (hz₀ : 4 * (m + n + 1) * z₀ = 1 + (n + 1) / (m + n + 2) + n / (m + n)) {z : ℂ}
    (hz : ‖z‖ = 1 / 2) :
    (padeDen m n).eval (z - z₀) ≠ 0 ∧
      Real.exp z.re * ‖exp z - exp z₀ * (padeNum m n).eval (z - z₀) / (padeDen m n).eval (z - z₀)‖ ≤
        n ! * m ! / ((m + n)! * (m + n + 1)!) * (1 / 2) ^ (m + n + 1) *
          Real.exp (9 / (8 * (m + n + 1))) * (1 + 1 / (4 * (m + n + 3))) /
            (1 - Real.exp 1 ^ 2 / (2 * (m + n))) := by
  have hNr : (8 : ℝ) ≤ m + n := by exact_mod_cast hN
  obtain ⟨hz₀0, hz₀1⟩ := shift_mem_Icc hz₀
  have hw : ‖z - z₀‖ ≤ 1 := by
    have : z₀ ≤ 1 / 2 := hz₀1.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
    calc ‖z - z₀‖ ≤ ‖z‖ + ‖(z₀ : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 := by rw [hz, norm_real, Real.norm_of_nonneg hz₀0]; linarith
  have hwre : (z - z₀).re = z.re - z₀ := by simp
  -- the three factors of the error: the denominator, the integral and `|w|^(N + 1)`
  have hqlow := exp_mul_le_norm_eval_padeDen m n hw
  have hIup := norm_integral_pow_mul_one_sub_pow_mul_exp_le m n hw
  have hpow := norm_sub_pow_le hz z₀ (m + n + 1)
  have hexp := exp_mul_exp_shift_le hz₀ z.re
  rw [hwre] at hqlow hIup
  have hc₁ : 0 < 1 - Real.exp 1 ^ 2 / (2 * (m + n)) := by
    have he : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hq₀ : (padeDen m n).eval (z - z₀) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hqlow
    linarith [mul_pos (Real.exp_pos (-(n / (m + n) * (z.re - z₀)))) hc₁]
  refine ⟨hq₀, ?_⟩
  rw [norm_exp_sub_exp_mul_eval_padeNum_div_eval_padeDen z₀ hq₀]
  set w : ℂ := z - z₀
  set I : ℂ := ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * exp (u * w)
  set μ : ℝ := (n + 1) / (m + n + 2)
  set ν : ℝ := n / (m + n)
  set B : ℝ := n ! * m ! / (m + n + 1)! with hB
  set c₁ : ℝ := 1 - Real.exp 1 ^ 2 / (2 * (m + n))
  set E₁ : ℝ := Real.exp (((m + n + 1 : ℕ) : ℝ) * (2 * z₀ ^ 2 - 4 * z₀ * z.re))
  calc Real.exp z.re * (Real.exp z₀ * (‖w‖ ^ (m + n + 1) * ‖I‖) /
        ((m + n)! * ‖(padeDen m n).eval w‖))
      ≤ Real.exp z.re * (Real.exp z₀ * ((1 / 2) ^ (m + n + 1) * E₁ *
          (B * Real.exp (μ * (z.re - z₀)) * (1 + 1 / (4 * (m + n + 3))))) /
          ((m + n)! * (Real.exp (-(ν * (z.re - z₀))) * c₁))) := by
        gcongr
    _ = B / (m + n)! * (1 / 2) ^ (m + n + 1) * (1 + 1 / (4 * (m + n + 3))) / c₁ *
        (Real.exp z.re * Real.exp z₀ * E₁ * Real.exp (μ * (z.re - z₀)) /
          Real.exp (-(ν * (z.re - z₀)))) := by
        field_simp
    _ ≤ B / (m + n)! * (1 / 2) ^ (m + n + 1) * (1 + 1 / (4 * (m + n + 3))) / c₁ *
        Real.exp (9 / (8 * (m + n + 1))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by
        rw [hB]
        field_simp

/-! ### The numerical constants -/

/-- The relative error factor `κ = e^(9 / (8 (N + 1))) (1 + 1 / (4 (N + 3))) / (1 - e² / (2 N))`
of the error on the circle is at most `e^(75 / (8 N))` for `N ≥ 8`. -/
private theorem exp_mul_one_add_div_one_sub_le {N : ℝ} (hN : 8 ≤ N) :
    Real.exp (9 / (8 * (N + 1))) * (1 + 1 / (4 * (N + 3))) / (1 - Real.exp 1 ^ 2 / (2 * N)) ≤
      Real.exp (75 / (8 * N)) := by
  have hN₀ : 0 < N := by linarith
  have he : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hpos : 0 < 1 - Real.exp 1 ^ 2 / (2 * N) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have h₁ : Real.exp (9 / (8 * (N + 1))) ≤ Real.exp (9 / (8 * N)) := by
    gcongr
    linarith
  have h₂ : 1 + 1 / (4 * (N + 3)) ≤ Real.exp (1 / (4 * N)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm]
    gcongr
    linarith
  have h₃ : 1 / (1 - Real.exp 1 ^ 2 / (2 * N)) ≤ Real.exp (8 / N) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hpos]
    have h8 : Real.exp 1 ^ 2 / (2 * N) ≤ 4 / N := by
      rw [div_le_div_iff₀ (by positivity) hN₀]
      nlinarith
    have h48 : 4 / N ≤ 1 / 2 := by rw [div_le_iff₀ hN₀]; linarith
    have hs : (0 : ℝ) ≤ 4 / N := by positivity
    rw [show 8 / N = 2 * (4 / N) by ring]
    nlinarith [mul_nonneg hs (sub_nonneg.2 h48), mul_le_mul_of_nonneg_left h8 hs]
  rw [div_eq_mul_one_div]
  calc _ ≤ Real.exp (9 / (8 * N)) * Real.exp (1 / (4 * N)) * Real.exp (8 / N) :=
        mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
          (one_div_pos.2 hpos).le (by positivity)
    _ = Real.exp (75 / (8 * N)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp
        ring

/-- The bound `2 K + e K²` of the error of Newman's product, with `K = F κ / 2` and `F` the
asymptotic constant, is at most `e^(10 / N) F` when `F ≤ 1 / (16 N)` and `N ≥ 8`. -/
private theorem two_mul_add_exp_one_mul_sq_le {N : ℝ} (hN : 8 ≤ N) {F : ℝ} (hF₀ : 0 ≤ F)
    (hF : F ≤ 1 / (16 * N)) :
    2 * (F / 2 * (Real.exp (9 / (8 * (N + 1))) * (1 + 1 / (4 * (N + 3))) /
        (1 - Real.exp 1 ^ 2 / (2 * N)))) +
      Real.exp 1 * (F / 2 * (Real.exp (9 / (8 * (N + 1))) * (1 + 1 / (4 * (N + 3))) /
        (1 - Real.exp 1 ^ 2 / (2 * N)))) ^ 2 ≤ Real.exp (10 / N) * F := by
  have hκ := exp_mul_one_add_div_one_sub_le hN
  set κ : ℝ := Real.exp (9 / (8 * (N + 1))) * (1 + 1 / (4 * (N + 3))) /
    (1 - Real.exp 1 ^ 2 / (2 * N))
  have hN₀ : 0 < N := by linarith
  have he₃ : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hκ₀ : 0 ≤ κ := by
    have : 0 < 1 - Real.exp 1 ^ 2 / (2 * N) := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    positivity
  have hκ8 : κ ≤ 8 := by
    refine hκ.trans ((Real.exp_le_exp.2 ?_).trans (show Real.exp 2 ≤ 8 by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]))
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the quadratic term is a relative error `3 / (8 N)`
  have hsmall : Real.exp 1 * F * κ / 4 ≤ 3 / (8 * N) := by
    calc Real.exp 1 * F * κ / 4 ≤ 3 * (1 / (16 * N)) * 8 / 4 := by gcongr
      _ = 3 / (8 * N) := by field_simp; ring
  calc 2 * (F / 2 * κ) + Real.exp 1 * (F / 2 * κ) ^ 2 = F * κ * (1 + Real.exp 1 * F * κ / 4) := by
        ring
    _ ≤ F * Real.exp (75 / (8 * N)) * Real.exp (3 / (8 * N)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hκ hF₀) ?_ (by positivity) (by positivity)
        refine le_trans ?_ (Real.add_one_le_exp _)
        linarith
    _ ≤ Real.exp (10 / N) * F := by
        rw [mul_assoc, ← Real.exp_add, mul_comm]
        gcongr
        rw [← add_div, div_le_div_iff₀ (by positivity) hN₀]
        nlinarith

/-- The asymptotic constant `m! n! / (2^N N! (N + 1)!)` is at most `1 / (16 N)` for
`N = m + n ≥ 8`. -/
private theorem factorial_mul_factorial_div_le {m n : ℕ} (hN : 8 ≤ m + n) :
    (m ! * n ! : ℝ) / (2 ^ (m + n) * (m + n)! * (m + n + 1)!) ≤ 1 / (16 * (m + n)) := by
  have h₁ : m ! * n ! ≤ (m + n)! :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m n)
  have h₂ : 16 ≤ 2 ^ (m + n) := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hN)
  have h₃ : m + n ≤ (m + n + 1)! := (Nat.le_succ _).trans (Nat.self_le_factorial _)
  have h : m ! * n ! * (16 * (m + n)) ≤ 2 ^ (m + n) * (m + n)! * (m + n + 1)! := by
    calc m ! * n ! * (16 * (m + n)) ≤ (m + n)! * (2 ^ (m + n) * (m + n + 1)!) :=
          Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
      _ = _ := by ring
  have hNr : (8 : ℝ) ≤ m + n := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- **Newman's product is close to `eˣ`**: for `|z| = 1 / 2` and the
shifted Padé approximant `r(z) = e^z₀ p(z - z₀) / q(z - z₀)`, the error
`|e^(2 Re z) - |r(z)|²| = ||e^z|² - |r(z)|²|` is at most
`e^(10 / N) m! n! / (2^N N! (N + 1)!)`, `N = m + n ≥ 8`. -/
private theorem abs_sq_norm_exp_sub_sq_norm_le {m n : ℕ} (hN : 8 ≤ m + n) {z₀ : ℝ}
    (hz₀ : 4 * (m + n + 1) * z₀ = 1 + (n + 1) / (m + n + 2) + n / (m + n)) {z : ℂ}
    (hz : ‖z‖ = 1 / 2) :
    |‖exp z‖ ^ 2 - ‖exp z₀ * (padeNum m n).eval (z - z₀) / (padeDen m n).eval (z - z₀)‖ ^ 2| ≤
      Real.exp (10 / (m + n)) * ((m ! * n ! : ℝ) / (2 ^ (m + n) * (m + n)! * (m + n + 1)!)) := by
  obtain ⟨-, hbound⟩ := pade_shift_bound hN hz₀ hz
  have hre : -(1 / 2) ≤ z.re := by linarith [(abs_le.1 ((abs_re_le_norm z).trans hz.le)).1]
  have hFsmall := factorial_mul_factorial_div_le hN
  have hNr : (8 : ℝ) ≤ m + n := by exact_mod_cast hN
  set r : ℂ := exp z₀ * (padeNum m n).eval (z - z₀) / (padeDen m n).eval (z - z₀)
  set F : ℝ := (m ! * n ! : ℝ) / (2 ^ (m + n) * (m + n)! * (m + n + 1)!) with hF
  set κ : ℝ := Real.exp (9 / (8 * (m + n + 1))) * (1 + 1 / (4 * (m + n + 3))) /
    (1 - Real.exp 1 ^ 2 / (2 * (m + n)))
  have hK : ‖exp z‖ * ‖exp z - r‖ ≤ F / 2 * κ := by
    rw [norm_exp]
    refine hbound.trans_eq ?_
    rw [hF, div_pow, one_pow, pow_succ]
    ring
  -- `|e^z - r| ≤ e^(1 / 2) K` since `|e^z| ≥ e^(-1 / 2)`
  have hδ₂ : ‖exp z - r‖ ^ 2 ≤ Real.exp 1 * (F / 2 * κ) ^ 2 := by
    have hδ : ‖exp z - r‖ ≤ Real.exp (1 / 2) * (F / 2 * κ) := by
      calc ‖exp z - r‖ = Real.exp (-z.re) * (‖exp z‖ * ‖exp z - r‖) := by
            rw [norm_exp, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (1 / 2) * (F / 2 * κ) :=
            mul_le_mul (Real.exp_le_exp.2 (by linarith)) hK (by positivity) (Real.exp_pos _).le
    calc ‖exp z - r‖ ^ 2 ≤ (Real.exp (1 / 2) * (F / 2 * κ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hδ 2
      _ = Real.exp 1 * (F / 2 * κ) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          norm_num
  -- `|A² - |r|²| ≤ |e^z - r| (2 A + |e^z - r|)` for `A = |e^z|`
  have hsq : |‖exp z‖ ^ 2 - ‖r‖ ^ 2| ≤ ‖exp z - r‖ * (2 * ‖exp z‖ + ‖exp z - r‖) := by
    have h₂ := norm_le_norm_add_norm_sub (exp z) r
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖exp z‖ + ‖r‖), mul_comm]
    exact mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith) (by positivity) (norm_nonneg _)
  calc |‖exp z‖ ^ 2 - ‖r‖ ^ 2| ≤ ‖exp z - r‖ * (2 * ‖exp z‖ + ‖exp z - r‖) := hsq
    _ = 2 * (‖exp z‖ * ‖exp z - r‖) + ‖exp z - r‖ ^ 2 := by ring
    _ ≤ 2 * (F / 2 * κ) + Real.exp 1 * (F / 2 * κ) ^ 2 := by linarith
    _ ≤ Real.exp (10 / (m + n)) * F := two_mul_add_exp_one_mul_sq_le hNr (by positivity) hFsmall

/-! ### Newman's product -/

/-- **Newman's product is rational in `x`**: there are real polynomials `S_p` and `S_q` of degrees
at most `m` and `n` with `S_p(x) = |p(z - z₀)|²` and `S_q(x) = |q(z - z₀)|²` for every
`x ∈ [-1, 1]`, where `z` is a point of the circle `|z| = 1 / 2` with `Re z = x / 2`. -/
private theorem exists_eval_eq_sq_norm_eval_padeNum_padeDen (m n : ℕ) (z₀ : ℝ) :
    ∃ SP SQ : ℝ[X], SP.natDegree ≤ m ∧ SQ.natDegree ≤ n ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      ∃ z : ℂ, ‖z‖ = 1 / 2 ∧ z.re = x / 2 ∧ SP.eval x = ‖(padeNum m n).eval (z - z₀)‖ ^ 2 ∧
        SQ.eval x = ‖(padeDen m n).eval (z - z₀)‖ ^ 2 := by
  -- the Padé polynomials have real coefficients
  set p : ℝ[X] := ∑ j ∈ range (m + 1),
    Polynomial.C (((m + n - j)! * m ! : ℝ) / ((m + n)! * (m - j)! * j !)) * X ^ j
  set q : ℝ[X] := ∑ j ∈ range (n + 1),
    Polynomial.C (((m + n - j)! * n ! : ℝ) / ((m + n)! * (n - j)! * j !) * (-1) ^ j) * X ^ j
  have hp (w : ℂ) : aeval w p = (padeNum m n).eval w := by
    rw [padeNum_def]
    simp only [p, map_sum, eval_finsetSum, map_mul, aeval_C, map_pow, aeval_X, eval_mul, eval_C,
      eval_pow, eval_X]
    push_cast
    rfl
  have hq (w : ℂ) : aeval w q = (padeDen m n).eval w := by
    rw [padeDen_def]
    simp only [q, map_sum, eval_finsetSum, map_mul, aeval_C, map_pow, aeval_X, eval_mul, eval_C,
      eval_pow, eval_X]
    push_cast
    rfl
  have hdeg (d : ℕ) (c : ℕ → ℝ) :
      ((∑ j ∈ range (d + 1), Polynomial.C (c j) * X ^ j).comp (X - Polynomial.C z₀)).natDegree ≤
        d :=
    natDegree_comp_le.trans ((Nat.mul_le_mul (natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (natDegree_C_mul_X_pow_le _ j).trans (Nat.lt_succ_iff.1 (mem_range.1 hj)))
        (natDegree_X_sub_C_le z₀)).trans_eq (mul_one d))
  obtain ⟨SP, hSPdeg, hSP⟩ :=
    (p.comp (X - Polynomial.C z₀)).exists_natDegree_le_and_eval_cos_eq_norm_aeval_sq (1 / 2)
  obtain ⟨SQ, hSQdeg, hSQ⟩ :=
    (q.comp (X - Polynomial.C z₀)).exists_natDegree_le_and_eval_cos_eq_norm_aeval_sq (1 / 2)
  refine ⟨SP, SQ, hSPdeg.trans (hdeg m _), hSQdeg.trans (hdeg n _), fun x hx ↦ ?_⟩
  -- the point `z = e^{iθ} / 2` with `x = cos θ`
  refine ⟨((1 / 2 : ℝ) : ℂ) * exp (Real.arccos x * I), ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by norm_num)]
  · rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_arccos hx.1 hx.2]
    ring
  · conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
    rw [hSP, aeval_comp]
    simp [hp]
  · conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
    rw [hSQ, aeval_comp]
    simp [hq]

/-! ### The upper bound -/

/-- **The upper half of Meinardus's asymptotics**: for `m + n ≥ 8`, the error of best uniform
approximation of `eˣ` on `[-1, 1]` by real rational functions of type `(m, n)` is at most
`e^(10 / (m + n)) m! n! / (2^(m + n) (m + n)! (m + n + 1)!)`. -/
theorem infDist_exp_rationalSet_le {m n : ℕ} (hN : 8 ≤ m + n) :
    Metric.infDist ((ContinuousMap.mk Real.exp Real.continuous_exp).restrict (Icc (-1) 1))
        (rationalSet (-1) 1 m n) ≤
      Real.exp (10 / (m + n)) * ((m ! * n ! : ℝ) / (2 ^ (m + n) * (m + n)! * (m + n + 1)!)) := by
  set z₀ : ℝ := (1 + (n + 1) / (m + n + 2) + n / (m + n)) / (4 * (m + n + 1)) with hz₀def
  have hz₀ : 4 * (m + n + 1) * z₀ = 1 + (n + 1) / (m + n + 2) + n / (m + n) := by
    rw [hz₀def]
    field_simp
  obtain ⟨SP, SQ, hSPdeg, hSQdeg, hpoint⟩ := exists_eval_eq_sq_norm_eval_padeNum_padeDen m n z₀
  have hSQ₀ (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : SQ.eval x ≠ 0 := by
    obtain ⟨z, hz, -, -, hQx⟩ := hpoint x hx
    rw [hQx]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (pade_shift_bound hN hz₀ hz).1)
  -- Newman's product `u(x) = |r(z)|²` as an element of `rationalSet (-1) 1 m n`
  let g : C(Icc (-1 : ℝ) 1, ℝ) :=
    { toFun x := Real.exp (2 * z₀) * SP.eval (x : ℝ) / SQ.eval (x : ℝ)
      continuous_toFun := Continuous.div (by fun_prop) (by fun_prop) fun x ↦ hSQ₀ x x.property }
  have hg : g ∈ rationalSet (-1) 1 m n := by
    refine mem_rationalSet_iff_exists_polynomial.2 ⟨Polynomial.C (Real.exp (2 * z₀)) * SP, SQ,
      (natDegree_C_mul_le _ _).trans hSPdeg, hSQdeg, hSQ₀, fun x ↦ ?_⟩
    simp [g]
  refine (Metric.infDist_le_dist_of_mem hg).trans
    ((ContinuousMap.dist_le (by positivity)).2 fun x ↦ ?_)
  obtain ⟨z, hz, hzre, hPx, hQx⟩ := hpoint x x.property
  refine Eq.trans_le ?_ (abs_sq_norm_exp_sub_sq_norm_le hN hz₀ hz)
  rw [Real.dist_eq, show ‖exp z‖ = Real.exp (x / 2) by rw [norm_exp, hzre]]
  simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, g, hPx, hQx, norm_div,
    norm_mul, Complex.norm_exp_ofReal, div_pow, mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring_nf

end TauCeti
