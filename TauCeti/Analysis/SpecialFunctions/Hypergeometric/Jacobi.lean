/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Jacobi polynomials as terminating `₂F₁`

The Taylor expansion at `1` gives the hypergeometric form (DLMF 18.5.7)

`P_n^{(α,β)}(1 - 2u) = (α + 1)_n / n! · ₂F₁(-n, n + α + β + 1; α + 1; u)`

when `(α + 1)_n ≠ 0`. In particular `u = 1` is allowed, as needed for the reduced matrix
elements of SU(2) at angle `π`. As in the Chebyshev formulas of
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChebyshevLegendre`, we compare
`Polynomial.eval_eq_sum_range_iterate_derivative_eval` with
`TauCeti.ordinaryHypergeometric_neg_nat_eq_sum`, here using `Polynomial.iterate_derivative_jacobi`.

The alternative form (DLMF 18.5.8) is written with `x = 1 + 2u`, so
that `(1 + x) / 2 = 1 + u` and `(x - 1) / (x + 1) = u / (1 + u)`:

`P_n^{(α,β)}(1 + 2u) = (α + 1)_n / n! · (1 + u)^n ₂F₁(-n, -n - β; α + 1; u / (1 + u))`,

whenever `(α + 1)_n ≠ 0` and `1 + u ≠ 0`. Here `P_n^{(α,β)}` is `Polynomial.jacobi α β n` and
`₂F₁` is Mathlib's `ordinaryHypergeometric`.

## Main results

* `Polynomial.eval_one_sub_two_mul_jacobi_eq_ordinaryHypergeometric`: the form in `u`.
* `Polynomial.eval_one_add_two_mul_jacobi_eq_ordinaryHypergeometric`: the form in `u / (1 + u)`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 18.5.7–18.5.8, <https://dlmf.nist.gov/18.5>.
-/

public section

open Finset
open scoped Nat

namespace Polynomial

/-- **The hypergeometric form of the Jacobi polynomial** (DLMF 18.5.7):
`P_n^{(α,β)}(1 - 2u) = (α + 1)_n / n! · ₂F₁(-n, n + α + β + 1; α + 1; u)`
when `(α + 1)_n ≠ 0`. The series terminates, so no restriction on `u` is required. -/
theorem eval_one_sub_two_mul_jacobi_eq_ordinaryHypergeometric {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (α β u : K) (n : ℕ)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0) :
    (jacobi α β n).eval (1 - 2 * u) =
      (ascPochhammer K n).eval (α + 1) / n ! *
        ordinaryHypergeometric (-n : K) (n + α + β + 1) (α + 1) u := by
  rw [eval_eq_sum_range_iterate_derivative_eval (Nat.lt_succ_of_le (natDegree_jacobi_le α β n)) 1,
    TauCeti.ordinaryHypergeometric_neg_nat_eq_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hak := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hα
  -- The shifted Jacobi value at 1 supplies the tail `(α + k + 1)_{n-k}` of `(α + 1)_n`.
  rw [iterate_derivative_jacobi α β hkn]
  simp only [eval_smul, eval_mul, eval_C, eval_one_jacobi, smul_eq_mul]
  rw [TauCeti.ascPochhammer_eval_eq_mul_of_le (α + 1) hkn, add_right_comm α 1,
    TauCeti.ascPochhammer_eval_neg_natCast, Nat.cast_choose K hkn]
  simp only [← eval_eq_smeval, Rat.smul_def]
  push_cast
  have hu : 1 - 2 * u - 1 = -1 * 2 * u := by ring
  rw [hu, mul_pow, mul_pow]
  field_simp

/-- The coefficient of `uⁱ (1 + u)^{k-i}` in `k! / (α + 1)_k · P_k^{(α,β)}(1 + 2u)` is the `i`-th
coefficient `(-k)_i (-k - β)_i / (i! (α + 1)_i)` of the terminating Gauss series
`₂F₁(-k, -k - β; α + 1; ·)`, for `i ≤ k`, when `(α + 1)_k ≠ 0`. -/
private theorem factorial_div_ascPochhammer_mul_jacobiCoeff (α β : ℂ) {i k : ℕ} (hik : i ≤ k)
    (hα : (ascPochhammer ℂ k).eval (α + 1) ≠ 0) :
    (k ! : ℂ) / (ascPochhammer ℂ k).eval (α + 1) * jacobiCoeff α β i (k - i) =
      (ascPochhammer ℂ i).eval (-(k : ℂ)) * (ascPochhammer ℂ i).eval (-(k : ℂ) - β) /
        (i ! * (ascPochhammer ℂ i).eval (α + 1)) := by
  -- `(α + 1)_k = (α + 1)_i (α + i + 1)_{k-i}`
  have hsplit : (ascPochhammer ℂ k).eval (α + 1) =
      (ascPochhammer ℂ i).eval (α + 1) * (ascPochhammer ℂ (k - i)).eval (α + i + 1) := by
    rw [add_right_comm α, ← TauCeti.ascPochhammer_add_eval, Nat.add_sub_cancel' hik]
  -- `(-k - β)_i = (-1)^i (β + k - i + 1)_i`
  have hb : (ascPochhammer ℂ i).eval (-(k : ℂ) - β) =
      (-1) ^ i * (ascPochhammer ℂ i).eval (β + (k - i : ℕ) + 1) := by
    rw [← TauCeti.ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hik]
    congr 1
    ring
  rw [hsplit] at hα ⊢
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hα
  have hi : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have hki : ((k - i)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (k - i).factorial_ne_zero
  rw [jacobiCoeff_def, hb, TauCeti.ascPochhammer_eval_neg_natCast, Nat.cast_choose ℂ hik,
    ← eval_eq_smeval, ← eval_eq_smeval, Rat.smul_def]
  push_cast
  field_simp
  rw [pow_right_comm, neg_one_sq, one_pow, mul_one]

/-- **The hypergeometric form of the Jacobi polynomial** (DLMF 18.5.8, written with
`x = 1 + 2u`, so that `(1 + x) / 2 = 1 + u` and `(x - 1) / (x + 1) = u / (1 + u)`):
`P_n^{(α,β)}(1 + 2u) = (α + 1)_n / n! · (1 + u)^n ₂F₁(-n, -n - β; α + 1; u / (1 + u))`,
when `(α + 1)_n ≠ 0` and `1 + u ≠ 0`. -/
theorem eval_one_add_two_mul_jacobi_eq_ordinaryHypergeometric (α β u : ℂ) (n : ℕ)
    (hα : (ascPochhammer ℂ n).eval (α + 1) ≠ 0) (hu : 1 + u ≠ 0) :
    (jacobi α β n).eval (1 + 2 * u) =
      (ascPochhammer ℂ n).eval (α + 1) / n ! * (1 + u) ^ n *
        ordinaryHypergeometric (-n : ℂ) (-n - β) (α + 1) (u / (1 + u)) := by
  rw [eval_one_add_two_mul_jacobi, TauCeti.ordinaryHypergeometric_neg_nat_eq_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  -- the coefficient of `uⁱ (1 + u)ⁿ⁻ⁱ` is `(α + 1)_n / n!` times the `i`-th Gauss coefficient
  have hc : jacobiCoeff α β i (n - i) = (ascPochhammer ℂ n).eval (α + 1) / n ! *
      ((i ! : ℂ)⁻¹ * (ascPochhammer ℂ i).eval (-n : ℂ) * (ascPochhammer ℂ i).eval (-n - β) *
        ((ascPochhammer ℂ i).eval (α + 1))⁻¹) := by
    have hg : (i ! : ℂ)⁻¹ * (ascPochhammer ℂ i).eval (-n : ℂ) *
        (ascPochhammer ℂ i).eval (-n - β) * ((ascPochhammer ℂ i).eval (α + 1))⁻¹ =
        (ascPochhammer ℂ i).eval (-n : ℂ) * (ascPochhammer ℂ i).eval (-n - β) /
          (i ! * (ascPochhammer ℂ i).eval (α + 1)) := by
      ring
    rw [hg, ← factorial_div_ascPochhammer_mul_jacobiCoeff α β hin hα]
    field_simp
  have hpow : (1 + u) ^ n = (1 + u) ^ i * (1 + u) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hin]
  have hui : (1 + u) ^ i ≠ 0 := pow_ne_zero i hu
  rw [hc, smul_eq_mul, div_pow, hpow]
  field_simp

end Polynomial
