/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The generating function of the Gegenbauer polynomials

For every real `λ`, and for `|t| ≤ 1` and `|z| < 1`,

`∑_l C_l^{(λ)}(t) zˡ = (1 - 2tz + z²)^{-λ}`.

Over a commutative `ℚ`-algebra the identity holds for formal power series in `z`, with the formal
binomial power `PowerSeries.binomialPow` on the right side: the differential equation
`(1 - 2tX + X²) F' = 2λ (t - X) F` of `F = (1 - 2tX + X²)^{-λ}` is the three-term recurrence of the
Gegenbauer polynomials. If `2t = w + w'` with `w w' = 1`, then
`1 - 2tX + X² = (1 - wX) (1 - w'X)`, and `F` is the product of two binomial series. For complex
numbers with `|wz| < 1` and `|w'z| < 1` both binomial series converge absolutely at `z`, and their
Cauchy product is the series above. For real `t` with `|t| ≤ 1` one takes `|w| = |w'| = 1`.

## Main results

* `Polynomial.mk_eval_gegenbauer`: the generating function as a formal power series.
* `Polynomial.eval_gegenbauer_eq_sum_antidiagonal`: Gegenbauer polynomials as a convolution of
  binomial coefficients.
* `Polynomial.hasSum_gegenbauer_cpow`: the generating function for complex `λ`, `t` and `z`.
* `Polynomial.hasSum_gegenbauer`: the generating function on the real disc.

## References

* NIST *Digital Library of Mathematical Functions*, formulas 18.5.11 and 18.12.4.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  §9.3.7 (1).

The comparison of the recurrence with the differential equation of the generating series is also
the method of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/GegenbauerSeries.lean` (`gegenbauerSeries_ode`,
`coeff_gegenbauerSeries_recurrence`), for ultraspherical polynomials over `ℂ`.
-/

public section

open Finset

namespace Polynomial

section Algebraic

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- **Formal generating function of the Gegenbauer polynomials**: in `R⟦X⟧`,
`∑_n C_n^{(λ)}(x) Xⁿ = (1 - 2xX + X²)^{-λ}`, where the right side is a formal binomial power. -/
theorem mk_eval_gegenbauer (lam x : R) :
    PowerSeries.mk (fun n ↦ (gegenbauer lam n).eval x) =
      (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2).binomialPow (-lam) := by
  set Q : PowerSeries R := 1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2 with hQdef
  have hQ : PowerSeries.constantCoeff Q = 1 := by simp [Q]
  have hQ' : PowerSeries.derivative Q = -PowerSeries.C (2 * x) + 2 * PowerSeries.X := by
    simp [Q, two_mul]
  set F := Q.binomialPow (-lam)
  -- The differential equation of `F`, with the powers of `X` on the left.
  have hode : PowerSeries.derivative F -
        PowerSeries.C (2 * x) * (PowerSeries.X * PowerSeries.derivative F) +
          PowerSeries.X * (PowerSeries.X * PowerSeries.derivative F) =
      PowerSeries.C (2 * lam * x) * F - PowerSeries.C (2 * lam) * (PowerSeries.X * F) := by
    have h := PowerSeries.mul_derivative_binomialPow hQ (-lam)
    rw [hQ', PowerSeries.smul_eq_C_mul] at h
    simp only [map_mul, map_neg, map_ofNat] at h hQdef ⊢
    linear_combination h - PowerSeries.derivative F * hQdef
  ext n
  rw [PowerSeries.coeff_mk]
  induction n using Nat.twoStepInduction with
  | zero => simp [F, hQ]
  | one =>
    have hQ1 : PowerSeries.coeff 1 Q = -(2 * x) := by simp [Q, PowerSeries.coeff_X_pow]
    rw [PowerSeries.coeff_one_binomialPow hQ, hQ1, gegenbauer_one, eval_mul, eval_C, eval_X,
      smul_eq_mul]
    ring
  | more n ih₀ ih₁ =>
    have h := congrArg (eval x) (gegenbauer_add_two lam n)
    simp only [eval_mul, eval_sub, eval_C, eval_X, ih₀, ih₁] at h
    have hn : IsUnit ((n : R) + 2) := by
      have := (IsUnit.mk0 ((n : ℚ) + 2) (by positivity)).map (algebraMap ℚ R)
      simpa [map_ofNat] using this
    refine hn.mul_left_cancel ?_
    have hc := congrArg (PowerSeries.coeff (n + 1)) hode
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative] at hc
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul] at hc
      push_cast at h hc ⊢
      linear_combination h - hc
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hc
      push_cast at h hc ⊢
      linear_combination h - hc

/-- **Gegenbauer polynomials as a convolution of binomial coefficients** (DLMF 18.5.11): if
`w + w' = 2x` and `w w' = 1`, then `C_n^{(λ)}(x) = ∑_{j+k=n} (λ)_j (λ)_k / (j! k!) wʲ w'ᵏ`. Here
`Ring.multichoose λ j = (λ)_j / j!`. -/
theorem eval_gegenbauer_eq_sum_antidiagonal (lam : R) {x w w' : R} (hx : w + w' = 2 * x)
    (hw : w * w' = 1) (n : ℕ) :
    (gegenbauer lam n).eval x =
      ∑ ij ∈ antidiagonal n,
        (Ring.multichoose lam ij.1 * w ^ ij.1) * (Ring.multichoose lam ij.2 * w' ^ ij.2) := by
  have hQ : 1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2 =
      (1 - PowerSeries.C w * PowerSeries.X) * (1 - PowerSeries.C w' * PowerSeries.X) := by
    have hC : PowerSeries.C w * PowerSeries.C w' = (1 : PowerSeries R) := by
      rw [← map_mul, hw, map_one]
    rw [← hx, map_add]
    linear_combination -PowerSeries.X ^ 2 * hC
  have h := congrArg (PowerSeries.coeff n) (mk_eval_gegenbauer lam x)
  rw [hQ, PowerSeries.binomialPow_mul (by simp) (by simp), PowerSeries.coeff_mk,
    PowerSeries.coeff_mul] at h
  simpa only [PowerSeries.coeff_binomialPow_one_sub_C_mul_X_neg, smul_eq_mul] using h

end Algebraic

/-- **Generating function of the Gegenbauer polynomials, complex form**: if `w + w' = 2t` and
`w w' = 1`, then `∑_l C_l^{(λ)}(t) zˡ = (1 - 2tz + z²)^{-λ}`, with the principal power, for
`|wz| < 1` and `|w'z| < 1`. -/
theorem hasSum_gegenbauer_cpow (lam : ℂ) {t w w' z : ℂ} (ht : w + w' = 2 * t) (hw : w * w' = 1)
    (h : ‖w * z‖ < 1) (h' : ‖w' * z‖ < 1) :
    HasSum (fun l : ℕ ↦ (gegenbauer lam l).eval t * z ^ l)
      ((1 - 2 * t * z + z ^ 2) ^ (-lam)) := by
  have hs := TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := lam) h
  have hs' := TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := lam) h'
  have hre {u : ℂ} (hu : ‖u‖ < 1) : 0 < (1 - u).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm u]
  have hprod : 1 - 2 * t * z + z ^ 2 = (1 - w * z) * (1 - w' * z) := by
    linear_combination z * ht - z ^ 2 * hw
  rw [hprod, TauCeti.mul_cpow_of_re_pos (hre h) (hre h'), ← hs.tsum_eq, ← hs'.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs.summable.norm hs'.summable.norm]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hs.summable.norm
    hs'.summable.norm).of_norm.hasSum.congr_fun fun l ↦ ?_
  rw [eval_gegenbauer_eq_sum_antidiagonal lam ht hw, sum_mul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [← mem_antidiagonal.mp hij]
  ring

/-- **Generating function of the Gegenbauer polynomials on the disc** (DLMF 18.12.4): for every
real `λ`, and for `|t| ≤ 1` and `|z| < 1`, `∑_l C_l^{(λ)}(t) zˡ = (1 - 2tz + z²)^{-λ}`. -/
theorem hasSum_gegenbauer (lam : ℝ) {t z : ℝ} (ht : |t| ≤ 1) (hz : |z| < 1) :
    HasSum (fun l : ℕ ↦ (gegenbauer lam l).eval t * z ^ l)
      ((1 - 2 * t * z + z ^ 2) ^ (-lam)) := by
  have hsq : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr ht))
  -- `w = t + i √(1 - t²)` has modulus `1` and real part `t`.
  set w : ℂ := ⟨t, √(1 - t ^ 2)⟩
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, hsq, add_sub_cancel,
      Real.sqrt_one]
  have hlt {u : ℂ} (hu : ‖u‖ = 1) : ‖u * z‖ < 1 := by
    rwa [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbase : 0 ≤ 1 - 2 * t * z + z ^ 2 := by
    nlinarith [sq_nonneg (t - z), (sq_le_one_iff_abs_le_one t).mpr ht]
  have h := hasSum_gegenbauer_cpow (lam : ℂ) (t := t) (w := w) (w' := star w) (z := z)
    (by simp [Complex.add_conj, w]) (by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm])
    (hlt hnorm) (hlt (by rw [norm_star, hnorm]))
  rw [← Complex.hasSum_ofReal, Complex.ofReal_cpow hbase]
  push_cast
  refine h.congr_fun fun l ↦ ?_
  simpa using congrArg (· * (z : ℂ) ^ l)
    (eval_map_apply Complex.ofRealHom (p := gegenbauer lam l) t).symm

end Polynomial
