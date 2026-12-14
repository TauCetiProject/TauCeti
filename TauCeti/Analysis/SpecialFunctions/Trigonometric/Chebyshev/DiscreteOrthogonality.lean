/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Trigonometric.RootsOfUnity

/-!
# Discrete orthogonality of the Chebyshev polynomials at the extrema nodes

At the Chebyshev extrema nodes `x_j = cos (jπ/n)` (Mathlib's `Polynomial.Chebyshev.node n j`),
the Chebyshev polynomial `T_k` takes the value `cos (kjπ/n)`, and the nodes are symmetric about
`0`. With the weights `c_k = 1` for `k = 0, n` and `c_k = 2` for `0 < k < n`, the polynomials
`T_0, …, T_n` are orthogonal for the weighted sum over the nodes,

`∑_{k=0}^{n} c_k T_k(x_i) T_k(x_j) = [i = j] · 2n / c_j`

for `n ≠ 0` and `i, j ≤ n`, a consequence of the discrete orthogonality of cosines over a half
period (`Real.sum_range_ite_mul_cos_mul_pi_div`). These are the relations behind the discrete
cosine transform of type I and the Clenshaw–Curtis quadrature weights.

## Main results

* `Polynomial.Chebyshev.T_real_node`: `T_k(cos (jπ/n)) = cos (kjπ/n)`.
* `Polynomial.Chebyshev.node_sub`: `x_{n-j} = -x_j` for `j ≤ n`, `n ≠ 0`.
* `Polynomial.Chebyshev.sum_range_ite_mul_eval_T_node_mul_eval_T_node`: discrete orthogonality
  at the extrema nodes.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 3 and
  Chapter 19.
* J. C. Mason, D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, 2003, §4.6.
-/

public section

open Finset Polynomial Real

namespace Polynomial.Chebyshev

/-- At the Chebyshev extrema node `cos (jπ/n)`, the Chebyshev polynomial `T_k` takes the value
`cos (kjπ/n)`. -/
theorem T_real_node (k n j : ℕ) : (T ℝ k).eval (node n j) = cos (k * j * π / n) := by
  rw [node, T_real_cos]
  congr 1
  push_cast
  ring

/-- The extrema nodes are symmetric about `0`: `x_{n-j} = -x_j` for `j ≤ n`, if `n ≠ 0`. -/
theorem node_sub {n j : ℕ} (hn : n ≠ 0) (hj : j ≤ n) : node n (n - j) = -node n j := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [node, node, Nat.cast_sub hj, ← cos_pi_sub]
  congr 1
  field_simp

/-- **Discrete orthogonality of the Chebyshev polynomials at the extrema nodes.** For `n ≠ 0` and
`i, j ≤ n`, `∑_{k=0}^{n} c_k T_k(x_i) T_k(x_j)` is `0` for `i ≠ j`, `2n` for `i = j ∈ {0, n}` and
`n` for `0 < i = j < n`, where `x_i = cos (iπ/n)`, `c_k = 1` for `k = 0, n` and `c_k = 2`
otherwise. -/
theorem sum_range_ite_mul_eval_T_node_mul_eval_T_node {n : ℕ} (hn : n ≠ 0) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k ∈ range (n + 1), (if k = 0 ∨ k = n then (1 : ℝ) else 2) *
        (T ℝ k).eval (node n i) * (T ℝ k).eval (node n j) =
      if i = j then (if j = 0 ∨ j = n then 2 * (n : ℝ) else n) else 0 := by
  -- The product formula `2 cos a cos b = cos (a + b) + cos (a - b)` at `a = kiπ/n`, `b = kjπ/n`.
  have hprod (k : ℕ) : (if k = 0 ∨ k = n then (1 : ℝ) else 2) *
      (T ℝ k).eval (node n i) * (T ℝ k).eval (node n j) =
      ((if k = 0 ∨ k = n then (1 : ℝ) else 2) * cos (((i + j : ℤ) : ℝ) * k * π / n) +
        (if k = 0 ∨ k = n then (1 : ℝ) else 2) * cos (((i - j : ℤ) : ℝ) * k * π / n)) / 2 := by
    have hsum : ((i + j : ℤ) : ℝ) * k * π / n = k * i * π / n + k * j * π / n := by
      push_cast
      ring
    have hdiff : ((i - j : ℤ) : ℝ) * k * π / n = k * i * π / n - k * j * π / n := by
      push_cast
      ring
    rw [T_real_node, T_real_node, hsum, hdiff, cos_add, cos_sub]
    ring
  simp only [hprod, ← sum_div, sum_add_distrib, Real.sum_range_ite_mul_cos_mul_pi_div hn]
  -- Divisibility by `2n` of `i + j` and of `i - j` for `i, j ≤ n`.
  have hi' : (i : ℤ) ≤ n := by omega
  have hj' : (j : ℤ) ≤ n := by omega
  have hn' : (0 : ℤ) < n := by omega
  have hplus : (2 * n : ℤ) ∣ (i + j : ℤ) ↔ i + j = 0 ∨ i + j = 2 * n := by
    constructor
    · rintro ⟨c, hc⟩
      rcases lt_trichotomy c 1 with h | rfl | h
      · left
        nlinarith [hi', hj', hn']
      · omega
      · nlinarith [hi', hj', hn']
    · rintro (h | h) <;> [exact ⟨0, by omega⟩; exact ⟨1, by omega⟩]
  have hminus : (2 * n : ℤ) ∣ (i - j : ℤ) ↔ i = j := by
    constructor
    · rintro ⟨c, hc⟩
      rcases lt_trichotomy c 0 with h | rfl | h
      · nlinarith [hi', hj', hn']
      · omega
      · nlinarith [hi', hj', hn']
    · rintro rfl
      simp
  simp only [hplus, hminus]
  split_ifs <;> first | (exfalso; omega) | ring

end Polynomial.Chebyshev
