/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.Lommel.Capital

/-!
# Exact remainder in the expansion of Lommel's function

In the large-argument expansion of $S_{μ,ν}$ (DLMF 11.9.9), the error after $N$ terms
is exactly $(-1)^N a_N(-μ,ν) S_{μ-2N,ν}$, with the product coefficients of DLMF 11.9.4.
Thus estimating the remainder reduces to bounding a single Lommel function of shifted order.
The identity holds even when the shifted parameters are exceptional, since
`Complex.lommelCapitalS_add_two` already includes the removable singularities.

* `Complex.lommelCapitalS_sub_sum` gives the remainder for any truncation.
* `Complex.lommelCapitalS_eq_sum_of_add_or_sub_eq` gives the terminating expansion
  when either $μ + ν$ or $μ - ν$ is a positive odd integer.

## References

* NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/11.9>.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 8.575–8.576.
-/

public section

namespace Complex

/-- Exact error after the first `N` terms of DLMF 11.9.9, for all complex orders and
nonzero arguments with principal powers. -/
theorem lommelCapitalS_sub_sum (μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    lommelCapitalS μ ν z - z ^ (μ - 1) * ∑ k ∈ Finset.range N,
      (-1) ^ k * (∏ m ∈ Finset.range k, ((-μ + 2 * (m + 1) - 1) ^ 2 - ν ^ 2)) *
        z ^ (-2 * (k : ℂ)) =
    (-1) ^ N * (∏ m ∈ Finset.range N, ((-μ + 2 * (m + 1) - 1) ^ 2 - ν ^ 2)) *
      lommelCapitalS (μ - 2 * N) ν z := by
  induction N with
  | zero => simp
  | succ N ih =>
    -- Lower the order in the previous remainder by two.
    have hstep := lommelCapitalS_add_two (μ - 2 * (N + 1)) ν hz
    rw [show μ - 2 * (N + 1 : ℂ) + 2 = μ - 2 * N by ring,
      show μ - 2 * (N + 1 : ℂ) + 1 = μ - 1 + -2 * N by ring,
      cpow_add _ _ hz] at hstep
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, hstep]
    rw [Finset.prod_range_succ, pow_succ, Nat.cast_succ]
    ring

/-- If `μ + ν = 2n + 1` or `μ - ν = 2n + 1`, the expansion DLMF 11.9.9 through index
`n` equals the Lommel function exactly. -/
theorem lommelCapitalS_eq_sum_of_add_or_sub_eq {μ ν : ℂ} {n : ℕ}
    (h : μ + ν = 2 * n + 1 ∨ μ - ν = 2 * n + 1) {z : ℂ} (hz : z ≠ 0) :
    lommelCapitalS μ ν z = z ^ (μ - 1) * ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * (∏ m ∈ Finset.range k, ((-μ + 2 * (m + 1) - 1) ^ 2 - ν ^ 2)) *
        z ^ (-2 * (k : ℂ)) := by
  have hzero : (-μ + 2 * (n + 1 : ℂ) - 1) ^ 2 - ν ^ 2 = 0 := by
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
    rcases h with h | h
    · left
      linear_combination -h
    · right
      linear_combination -h
  rw [← sub_eq_zero, lommelCapitalS_sub_sum μ ν hz, Finset.prod_range_succ, hzero]
  simp

end Complex
