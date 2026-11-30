/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.GaussSeries

/-!
# Values of digamma and its derivative at half-integers

Mathlib gives the values `ψ(1) = -γ`, `ψ(1/2) = -γ - 2 log 2` and `ψ(n + 1) = H_n - γ` of the
complex digamma function `ψ = Complex.digamma`. This file adds its values at the half-integers
`n + 1/2`, and the values of its derivative `ψ′` at `1` and at the half-integers `n - 1/2`.

## Main results

* `Complex.digamma_nat_add_half`: `ψ(n + 1/2) = -γ - 2 log 2 + 2 ∑_{k < n} 1 / (2k + 1)`.
* `Complex.deriv_digamma_one`: `ψ′(1) = π² / 6`.
* `Complex.deriv_digamma_one_half`: `ψ′(1/2) = π² / 2`.
* `Complex.deriv_digamma_nat_sub_half`: for `n ≥ 1`,
  `ψ′(n - 1/2) = π² / 2 - 4 ∑_{k = 1}^{n - 1} 1 / (2k - 1)²`.

The values of `ψ′` are read off Gauss' series `ψ′(s) = ∑ₖ 1 / (s + k)²`
(`Complex.hasSum_deriv_digamma`). At `s = 1` it is the series of `ζ(2) = π² / 6`. At `s = 1/2`
it is `4` times the sum of `1 / m²` over odd `m`, which is `3/4` of `ζ(2)`, since the even terms
sum to `ζ(2) / 4`. Removing the first `n - 1` terms of the series at `1/2` gives the value at
`n - 1/2`.

## References

* [NIST DLMF, equations 5.4.12, 5.4.13 and 5.4.15](https://dlmf.nist.gov/5.4).
* [NIST DLMF, equation 5.15.4](https://dlmf.nist.gov/5.15.E4).
* N. N. Lebedev, *Special Functions and Their Applications*, §1.3, (1.3.9).
-/

public section

open Finset Real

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

/-- Gauss' series for `ψ′` at `1`, reindexed: `∑ₘ 1 / m² = ψ′(1)`, the term at `m = 0` being `0`
by convention. -/
private theorem hasSum_one_div_natCast_sq_deriv_digamma_one :
    HasSum (fun m : ℕ ↦ 1 / (m : ℂ) ^ 2) (deriv digamma 1) := by
  have h := hasSum_deriv_digamma (s := 1) (ne_neg_natCast_of_re_pos (by norm_num))
  rw [← hasSum_nat_add_iff' 1]
  simpa [add_comm] using h

/-- The derivative of digamma at `1`: `ψ′(1) = ζ(2) = π² / 6` (DLMF 5.4.12). -/
theorem deriv_digamma_one : deriv digamma 1 = π ^ 2 / 6 := by
  have h := hasSum_ofReal.mpr hasSum_zeta_two
  push_cast at h
  exact hasSum_one_div_natCast_sq_deriv_digamma_one.unique h

/-- The derivative of digamma at `1/2`: `ψ′(1/2) = 3 ζ(2) = π² / 2` (DLMF 5.4.13). -/
theorem deriv_digamma_one_half : deriv digamma (1 / 2) = π ^ 2 / 2 := by
  have hζ := hasSum_one_div_natCast_sq_deriv_digamma_one
  -- The even terms `1 / (2k)²` of `∑ₘ 1 / m²` sum to `ψ′(1) / 4`.
  have heven : HasSum (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℂ) ^ 2) (deriv digamma 1 / 4) := by
    convert hζ.div_const 4 using 1
    ext k
    push_cast
    ring
  -- The odd terms `1 / (2k + 1)²` are the terms `1 / (1/2 + k)²` of Gauss' series at `1/2`,
  -- divided by `4`.
  have hodd : HasSum (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℂ) ^ 2) (deriv digamma (1 / 2) / 4) := by
    have h := hasSum_deriv_digamma (s := 1 / 2) (ne_neg_natCast_of_re_pos (by norm_num))
    convert h.div_const 4 using 1
    ext k
    rw [one_div_half_add_natCast_sq]
    push_cast
    ring
  have h := hζ.unique (heven.even_add_odd hodd)
  rw [deriv_digamma_one] at h
  linear_combination (-4 : ℂ) * h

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
