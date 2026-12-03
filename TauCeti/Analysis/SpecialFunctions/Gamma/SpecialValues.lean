/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Values of digamma and polygamma at integers and half-integers

Mathlib gives the values `ψ(1) = -γ`, `ψ(1/2) = -γ - 2 log 2` and `ψ(n + 1) = H_n - γ` of the
complex digamma function `ψ = Complex.digamma`. This file adds its values at the half-integers
`n + 1/2`, the values of the polygamma functions `ψ⁽ⁿ⁾ = Complex.polygamma n`, `n ≥ 1`, at `1`
and `1/2` in terms of the Riemann zeta function, and the values of the trigamma function `ψ′` at
the half-integers `n - 1/2`.

## Main results

* `Complex.digamma_nat_add_half`: `ψ(n + 1/2) = -γ - 2 log 2 + 2 ∑_{k < n} 1 / (2k + 1)`.
* `Complex.polygamma_apply_one`: for `n ≥ 1`, `ψ⁽ⁿ⁾(1) = (-1)ⁿ⁺¹ n! ζ(n + 1)`.
* `Complex.polygamma_apply_one_half`: for `n ≥ 1`,
  `ψ⁽ⁿ⁾(1/2) = (-1)ⁿ⁺¹ n! (2ⁿ⁺¹ - 1) ζ(n + 1)`.
* `Complex.deriv_digamma_one`: `ψ′(1) = π² / 6`.
* `Complex.deriv_digamma_one_half`: `ψ′(1/2) = π² / 2`.
* `Complex.deriv_digamma_nat_sub_half`: for `n ≥ 1`,
  `ψ′(n - 1/2) = π² / 2 - 4 ∑_{k = 1}^{n - 1} 1 / (2k - 1)²`.

The values of `ψ⁽ⁿ⁾` are read off its series `ψ⁽ⁿ⁾(s) = (-1)ⁿ⁺¹ n! ∑ₖ (s + k)^{-n-1}`
(`Complex.hasSum_polygamma`). At `s = 1` it is the series of `ζ(n + 1)`. At `s = 1/2` it is
`2ⁿ⁺¹` times the sum of `m^{-n-1}` over odd `m`, which is `1 - 2^{-n-1}` times `ζ(n + 1)`, since
the even terms sum to `2^{-n-1} ζ(n + 1)`. The values of `ψ′ = ψ⁽¹⁾` at `1` and `1/2` are the
case `n = 1`, with `ζ(2) = π² / 6`. Removing the first `n - 1` terms of Gauss' series
`ψ′(s) = ∑ₖ 1 / (s + k)²` at `1/2` gives the value at `n - 1/2`.

## References

* [NIST DLMF, equations 5.4.12, 5.4.13 and 5.4.15](https://dlmf.nist.gov/5.4).
* [NIST DLMF, equations 5.15.2, 5.15.3 and 5.15.4](https://dlmf.nist.gov/5.15).
* N. N. Lebedev, *Special Functions and Their Applications*, §1.3, (1.3.9).
-/

public section

open Finset Real
open scoped Nat

namespace Complex

/-- `1/2 + k = (2k + 1) / 2`, the form in which the half-integer terms are compared. -/
private theorem half_add_natCast (k : ℕ) : 1 / 2 + (k : ℂ) = (2 * k + 1) / 2 := by
  ring

/-- The value of digamma at a half-integer: `ψ(n + 1/2) = -γ - 2 log 2 + 2 ∑_{k < n} 1 / (2k + 1)`
(DLMF 5.4.15). -/
theorem digamma_nat_add_half (n : ℕ) :
    digamma (n + 1 / 2) =
      -(eulerMascheroniConstant : ℂ) - 2 * log 2 + 2 * ∑ k ∈ range n, 1 / (2 * (k : ℂ) + 1) := by
  rw [add_comm, digamma_apply_add_nat (ne_neg_natCast_of_re_pos (by norm_num)), digamma_one_half,
    mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [half_add_natCast, inv_div]
    ring

/-- The terms of Gauss' series for `ψ′` at `1/2`: `1 / (1/2 + k)² = 4 / (2k + 1)²`. -/
private theorem one_div_half_add_natCast_sq (k : ℕ) :
    1 / (1 / 2 + (k : ℂ)) ^ 2 = 4 * (1 / (2 * (k : ℂ) + 1) ^ 2) := by
  rw [half_add_natCast, div_pow, one_div_div]
  ring

/-- **The polygamma functions at `1`**: for `n ≥ 1`, `ψ⁽ⁿ⁾(1) = (-1)ⁿ⁺¹ n! ζ(n + 1)`
(DLMF 5.15.2). -/
theorem polygamma_apply_one {n : ℕ} (hn : 1 ≤ n) :
    polygamma n 1 = (-1) ^ (n + 1) * n ! * riemannZeta (n + 1) := by
  -- `ζ(n + 1) = ∑ₖ 1 / (k + 1)ⁿ⁺¹`, the series of `ψ⁽ⁿ⁾(1)` without its factor `(-1)ⁿ⁺¹ n!`.
  have hζ : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ (n + 1)) (riemannZeta (n + 1)) := by
    have hs : 1 < ((n : ℂ) + 1).re := by simp; omega
    have h := ((summable_nat_add_iff 1).mpr (summable_one_div_nat_cpow.mpr hs)).hasSum
    push_cast at h
    rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hs] at h
    exact_mod_cast h
  refine (hasSum_polygamma hn (ne_neg_natCast_of_re_pos (by norm_num))).unique ?_
  convert hζ.mul_left ((-1 : ℂ) ^ (n + 1) * n !) using 2 with k
  rw [add_comm (k : ℂ), mul_one_div]

/-- **The polygamma functions at `1/2`**: for `n ≥ 1`,
`ψ⁽ⁿ⁾(1/2) = (-1)ⁿ⁺¹ n! (2ⁿ⁺¹ - 1) ζ(n + 1)` (DLMF 5.15.3). -/
theorem polygamma_apply_one_half {n : ℕ} (hn : 1 ≤ n) :
    polygamma n (1 / 2) = (-1) ^ (n + 1) * n ! * (2 ^ (n + 1) - 1) * riemannZeta (n + 1) := by
  -- The odd terms `(2k + 1)^{-n-1}` of the series of `ζ(n + 1)` sum to `(1 - 2^{-n-1}) ζ(n + 1)`,
  -- and `(k + 1/2)^{-n-1} = 2ⁿ⁺¹ (2k + 1)^{-n-1}`.
  have hodd := TauCeti.hasSum_two_mul_add_one_cpow_neg_riemannZeta
    (s := (n : ℂ) + 1) (by simp; omega)
  rw [← Nat.cast_add_one n] at hodd ⊢
  simp only [cpow_neg, cpow_natCast] at hodd
  refine (hasSum_polygamma hn (ne_neg_natCast_of_re_pos (by norm_num))).unique ?_
  convert hodd.mul_left ((-1 : ℂ) ^ (n + 1) * n ! * 2 ^ (n + 1)) using 1
  · ext k
    rw [add_comm (k : ℂ), half_add_natCast, div_pow]
    field_simp
  · field_simp

/-- The derivative of digamma at `1`: `ψ′(1) = ζ(2) = π² / 6` (DLMF 5.4.12). -/
theorem deriv_digamma_one : deriv digamma 1 = π ^ 2 / 6 := by
  rw [← polygamma_one, polygamma_apply_one le_rfl]
  norm_num [riemannZeta_two]

/-- The derivative of digamma at `1/2`: `ψ′(1/2) = 3 ζ(2) = π² / 2` (DLMF 5.4.13). -/
theorem deriv_digamma_one_half : deriv digamma (1 / 2) = π ^ 2 / 2 := by
  rw [← polygamma_one, polygamma_apply_one_half le_rfl]
  norm_num [riemannZeta_two]
  ring

/-- The derivative of digamma at a half-integer: for `n ≥ 1`,
`ψ′(n - 1/2) = π² / 2 - 4 ∑_{k = 1}^{n - 1} 1 / (2k - 1)²` (DLMF 5.15.4). -/
theorem deriv_digamma_nat_sub_half {n : ℕ} (hn : 1 ≤ n) :
    deriv digamma (n - 1 / 2) =
      π ^ 2 / 2 - 4 * ∑ k ∈ Icc 1 (n - 1), 1 / (2 * (k : ℂ) - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hhalf := hasSum_deriv_digamma (s := 1 / 2) (ne_neg_natCast_of_re_pos (by norm_num))
  -- Gauss' series at `m + 1/2` is the tail of the series at `1/2` after its first `m` terms.
  have htail := hasSum_deriv_digamma (s := ((m + 1 : ℕ) : ℂ) - 1 / 2)
    (ne_neg_natCast_of_re_pos (by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  rw [show (fun k : ℕ ↦ 1 / (((m + 1 : ℕ) : ℂ) - 1 / 2 + k) ^ 2) =
      fun k ↦ 1 / ((1 / 2 : ℂ) + ↑(k + m)) ^ 2 by ext k; push_cast; ring,
    hasSum_nat_add_iff (f := fun k : ℕ ↦ 1 / ((1 / 2 : ℂ) + k) ^ 2)] at htail
  have h := hhalf.unique htail
  rw [deriv_digamma_one_half] at h
  have hS : ∑ k ∈ range m, 1 / (1 / 2 + (k : ℂ)) ^ 2 =
      4 * ∑ k ∈ Icc 1 m, 1 / (2 * (k : ℂ) - 1) ^ 2 := by
    rw [mul_sum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [one_div_half_add_natCast_sq]
    push_cast
    ring
  rw [Nat.add_sub_cancel, ← hS]
  linear_combination -h

end Complex
