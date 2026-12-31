/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.PSeries.Double
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Thomae's transformation of `₃F₂` at unit argument

Two transformations between values at `z = 1` of the regularized function
`𝐅({a, b, c}; {d, e}; z) = regularizedHGFun {a, b, c} {d, e} z`. With `s = d + e - a - b - c`:

* the Kummer–Thomae transformation (DLMF 16.4.11), for `Re s > 0` and `Re(e - a) > 0`,
  `𝐅({a, b, c}; {d, e}; 1) = Γ(s) / Γ(e - a) · 𝐅({a, d - b, d - c}; {d, s + a}; 1)`;
* Thomae's transformation in symmetric form, for `Re a > 0` and `Re s > 0`,
  `Γ(a) 𝐅({a, b, c}; {d, e}; 1) = Γ(s) 𝐅({d - a, e - a, s}; {s + b, s + c}; 1)`.

The two conditions say that both series converge absolutely, provided that no upper parameter is a
nonpositive integer. Nothing else is assumed of the parameters: by the regularization, lower
parameters at the poles of `Γ` are included.

## Main results

* `Complex.regularizedHGFunCoeff_pair_eq_sum_antidiagonal`: Euler's transformation of the Gauss
  series, in terms of coefficients.
* `Complex.regularizedHGFun_thomae`: the Kummer–Thomae transformation.
* `Complex.regularizedHGFun_thomae_symmetric`: Thomae's transformation in symmetric form.

## Implementation notes

The usual proof integrates Euler's transformation of `₂F₁` against a beta density, which needs
additional conditions on the parameters that are then removed by analytic continuation. Here Euler's
transformation is used for the coefficients: it writes the left side as a double series, whose sums
in the other order are given by Gauss's theorem. The double series converges absolutely if
`Re(b + c - d) ≥ 0`, and the other case follows since the transformation is an involution that
changes the sign of `b + c - d`.

The symmetric form is the first transformation applied twice. The series in between converges if
`Re(e - b) > 0`; if not, then `Re(d - c) > 0`, and one exchanges `b` with `c` and `d` with `e`.

## References

* [NIST DLMF, equation 16.4.11](https://dlmf.nist.gov/16.4).
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Corollaries 3.3.5 and 3.3.6.
* K. Srinivasa Rao and V. Lakshminarayanan, *Generalized Hypergeometric Functions*, equations
  (4.96) and (4.98).

A different proof of the first transformation, by beta integrals and analytic continuation, is in
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/GeneralizedHypergeometric/Thomae.lean`.
-/

public section

open Asymptotics Filter Finset Polynomial
open scoped Nat

namespace Complex

/-- **Euler's transformation of the Gauss series, in terms of coefficients.** The coefficients
`Cₙ(a, b; c) = (a)ₙ (b)ₙ / (n! Γ(c + n))` of `𝐅(a, b; c; ·)` satisfy
`Cₙ(a, b; c) = ∑_{j + m = n} Cⱼ(c - a, c - b; c) (a + b - c)ₘ / m!`, for all complex parameters. -/
theorem regularizedHGFunCoeff_pair_eq_sum_antidiagonal (a b c : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a, b} {c} n = ∑ p ∈ antidiagonal n,
      regularizedHGFunCoeff {c - a, c - b} {c} p.1 * regularizedHGFunCoeff {a + b - c} 0 p.2 := by
  have h := TauCeti.sum_choose_mul_ascPochhammer_saalschutz n (a + b - c) (c - a) (c - b)
  rw [show a + b - c + (c - a) = b by ring, show a + b - c + (c - b) = a by ring,
    show b + (c - b) = c by ring] at h
  have hC : regularizedHGFunCoeff {a, b} {c} n = (n ! * Gamma (c + n))⁻¹ *
      ((ascPochhammer ℂ n).eval b * (ascPochhammer ℂ n).eval a) := by
    simp only [regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  rw [hC, ← h, mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hΓ := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (c + m) (n - m)
  rw [Nat.cast_sub hmn, show c + m + (n - m) = c + (n : ℂ) by ring] at hΓ
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnm : ((n - m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  rw [Nat.cast_choose ℂ hmn]
  simp only [regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_zero,
    Multiset.prod_zero, div_eq_mul_inv, mul_inv, hΓ]
  field_simp

/-- The factor `(a)ₙ / Γ(e + n)` that turns the coefficients of `𝐅(b, c; d; ·)` into those of
`𝐅({a, b, c}; {d, e}; ·)`. -/
private theorem isBigO_ascPochhammer_div_Gamma (a e : ℂ) :
    (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / Gamma (e + n)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (a - e).re := by
  have h := isBigO_regularizedHGFunCoeff (a := {a, 1}) (b := {e}) (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at h
  rw [show a + 1 - e - 1 = a - e by ring] at h
  refine h.congr_left fun n ↦ ?_
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, ascPochhammer_eval_one]
  field_simp

/-- The coefficients of `𝐅({a, b, c}; {d, e}; ·)` from those of `𝐅(b, c; d; ·)`. -/
private theorem regularizedHGFunCoeff_insert_insert (a b c d e : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a, b, c} {d, e} n =
      regularizedHGFunCoeff {b, c} {d} n * (ascPochhammer ℂ n).eval a / Gamma (e + n) := by
  rw [Multiset.pair_comm d e]
  exact regularizedHGFunCoeff_cons_cons a e {b, c} {d} n

/-- The Kummer–Thomae transformation when the double series behind it converges absolutely. -/
private theorem regularizedHGFun_thomae_of_nonneg {a b c d e : ℂ}
    (h : 0 < (d + e - a - b - c).re) (hr : 0 ≤ (b + c - d).re) :
    regularizedHGFun {a, b, c} {d, e} 1 =
      Gamma (d + e - a - b - c) / Gamma (e - a) *
        regularizedHGFun {a, d - b, d - c} {d, d + e - b - c} 1 := by
  have h' : 0 < (e - a).re := by
    simp only [sub_re, add_re] at h hr ⊢
    linarith
  set F : ℕ × ℕ → ℂ := fun x ↦ regularizedHGFunCoeff {d - b, d - c} {d} x.1 *
    regularizedHGFunCoeff {b + c - d} 0 x.2 *
      ((ascPochhammer ℂ (x.1 + x.2)).eval a / Gamma (e + (x.1 + x.2 : ℕ))) with hF
  have hsum : Summable F := by
    refine .of_norm ((summable_norm_mul_norm_mul_norm_add_of_isBigO_rpow
      (isBigO_regularizedHGFunCoeff (a := {d - b, d - c}) (b := {d}) (by simp))
      (isBigO_regularizedHGFunCoeff (a := {b + c - d}) (b := 0) (by simp))
      (isBigO_ascPochhammer_div_Gamma a e) ?_ ?_ ?_).congr fun x ↦ by simp only [hF, norm_mul])
    all_goals
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Multiset.sum_zero, sub_re, add_re, one_re, zero_re] at h h' hr ⊢
      linarith
  -- the sums over the diagonals `j + m = n` give the left side
  have hdiag : HasSum (regularizedHGFunCoeff {a, b, c} {d, e}) (∑' x, F x) := by
    have h := (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hsum.hasSum).sigma
      fun n ↦ (antidiagonal n).hasSum F
    refine h.congr_fun fun n ↦ ?_
    rw [regularizedHGFunCoeff_insert_insert, regularizedHGFunCoeff_pair_eq_sum_antidiagonal,
      mul_div_assoc, sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← mem_antidiagonal.mp hx]
  -- the sums over `m` are given by Gauss's theorem
  have hrow : HasSum (fun j ↦ Gamma (d + e - a - b - c) / Gamma (e - a) *
      regularizedHGFunCoeff {a, d - b, d - c} {d, d + e - b - c} j) (∑' x, F x) := by
    refine hsum.hasSum.prod_fiberwise fun j ↦ ?_
    have hg := (hasSum_coeff_regularizedGaussHGFunSeries_one (a := a + j) (b := b + c - d)
      (c := e + j) (by convert h using 2; ring)).mul_left
        (regularizedHGFunCoeff {d - b, d - c} {d} j * (ascPochhammer ℂ j).eval a)
    rw [show e + j - (a + j) - (b + c - d) = d + e - a - b - c by ring,
      show e + j - (a + j) = e - a by ring, show e + j - (b + c - d) = d + e - b - c + j by ring]
      at hg
    convert hg using 1
    · ext m
      simp only [hF, regularizedGaussHGFunSeries, regularizedHGFunSeries_coeff,
        TauCeti.ascPochhammer_add_eval, regularizedHGFunCoeff, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
        Multiset.map_zero, Multiset.prod_zero, Nat.cast_add, add_assoc]
      ring
    · rw [regularizedHGFunCoeff_insert_insert]
      ring
  rw [(hasSum_regularizedHGFunCoeff_one h).unique hdiag]
  exact hrow.unique ((hasSum_regularizedHGFunCoeff_one (by convert h' using 2; ring)).mul_left _)

/-- **The Kummer–Thomae transformation** (DLMF 16.4.11), regularized. For
`Re(d + e - a - b - c) > 0` and `Re(e - a) > 0`, the conditions of absolute convergence of the two
series, and all other values of the parameters,
`𝐅({a, b, c}; {d, e}; 1) =
  Γ(d + e - a - b - c) / Γ(e - a) · 𝐅({a, d - b, d - c}; {d, d + e - b - c}; 1)`. -/
theorem regularizedHGFun_thomae {a b c d e : ℂ} (h : 0 < (d + e - a - b - c).re)
    (h' : 0 < (e - a).re) :
    regularizedHGFun {a, b, c} {d, e} 1 =
      Gamma (d + e - a - b - c) / Gamma (e - a) *
        regularizedHGFun {a, d - b, d - c} {d, d + e - b - c} 1 := by
  rcases le_total 0 (b + c - d).re with hr | hr
  · exact regularizedHGFun_thomae_of_nonneg h hr
  -- the transformation is an involution that changes the sign of `b + c - d`
  have hs : d + (d + e - b - c) - a - (d - b) - (d - c) = e - a := by ring
  have hx : d + e - b - c - a = d + e - a - b - c := by ring
  have key := regularizedHGFun_thomae_of_nonneg (a := a) (b := d - b) (c := d - c) (d := d)
    (e := d + e - b - c) (by rwa [hs])
    (by simp only [sub_re, add_re] at hr ⊢; linarith)
  rw [hs, hx, sub_sub_cancel, sub_sub_cancel,
    show d + (d + e - b - c) - (d - b) - (d - c) = e by ring] at key
  rw [key]
  field_simp [Gamma_ne_zero_of_re_pos h, Gamma_ne_zero_of_re_pos h']

/-- **Thomae's transformation in symmetric form**, regularized. For `Re a > 0` and `Re s > 0`, where
`s = d + e - a - b - c`, and all other values of the parameters,
`Γ(a) 𝐅({a, b, c}; {d, e}; 1) = Γ(s) 𝐅({d - a, e - a, s}; {s + b, s + c}; 1)`. -/
theorem regularizedHGFun_thomae_symmetric {a b c d e : ℂ} (ha : 0 < a.re)
    (hs : 0 < (d + e - a - b - c).re) :
    Gamma a * regularizedHGFun {a, b, c} {d, e} 1 =
      Gamma (d + e - a - b - c) *
        regularizedHGFun {d - a, e - a, d + e - a - b - c} {d + e - a - c, d + e - a - b} 1 := by
  wlog hb : 0 < (e - b).re generalizing b c d e
  · -- otherwise `Re(d - c) > 0`, and both sides are symmetric under `b ↔ c`, `d ↔ e`
    have h := this (b := c) (c := b) (d := e) (e := d) (by convert hs using 2; ring)
      (by simp only [sub_re, add_re] at hs hb ⊢; linarith)
    rw [add_comm e d, show d + e - a - c - b = d + e - a - b - c by ring] at h
    rw [show ({a, b, c} : Multiset ℂ) = {a, c, b} by rw [Multiset.pair_comm b],
      Multiset.pair_comm d, h, Multiset.pair_comm (d + e - a - b),
      show ({d - a, e - a, d + e - a - b - c} : Multiset ℂ) =
        {e - a, d - a, d + e - a - b - c} from Multiset.cons_swap _ _ _]
  -- apply the Kummer–Thomae transformation to both sides
  have h₁ := regularizedHGFun_thomae (a := b) (b := a) (c := c) (d := d) (e := e)
    (by convert hs using 2; ring) hb
  have h₂ := regularizedHGFun_thomae (a := d - a) (b := e - a) (c := d + e - a - b - c)
    (d := d + e - a - c) (e := d + e - a - b) (by convert ha using 2; ring)
    (by convert hb using 2; ring)
  rw [show d + e - b - a - c = d + e - a - b - c by ring] at h₁
  rw [show d + e - a - c + (d + e - a - b) - (d - a) - (e - a) - (d + e - a - b - c) = a by ring,
    show d + e - a - b - (d - a) = e - b by ring, show d + e - a - c - (e - a) = d - c by ring,
    show d + e - a - c - (d + e - a - b - c) = b by ring,
    show d + e - a - c + (d + e - a - b) - (e - a) - (d + e - a - b - c) = d by ring] at h₂
  rw [show ({a, b, c} : Multiset ℂ) = {b, a, c} from Multiset.cons_swap a b {c}, h₁, h₂,
    show ({d - a, d - c, b} : Multiset ℂ) = {b, d - a, d - c} by
      rw [Multiset.pair_comm (d - c)]; exact Multiset.cons_swap _ _ _,
    Multiset.pair_comm d]
  ring

end Complex
