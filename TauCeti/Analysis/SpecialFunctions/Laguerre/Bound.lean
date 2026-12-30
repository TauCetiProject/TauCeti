/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.MatrixElement
import TauCeti.RingTheory.Polynomial.Laguerre.Recurrence

/-!
# The exponential bound for Laguerre polynomials

For a natural number `k` and `x ≥ 0`, the Laguerre polynomials satisfy
`|Lₙ^{(k)}(x)| ≤ C(n + k, k) e^{x/2}`. The constant is the value `Lₙ^{(k)}(0)`. This is DLMF 18.14.8
for integer parameters.

The case `k = 0` is the unitarity bound `TauCeti.norm_laguerre_le` on the diagonal, and the general
case follows by summation over the degree.

## Main results

* `Polynomial.abs_eval_laguerre_natCast_le`: `|Lₙ^{(k)}(x)| ≤ C(n + k, k) e^{x/2}` for `x ≥ 0`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>, 18.14.8.
-/

public section

namespace Polynomial

/-- For `x ≥ 0` and natural numbers `k` and `n`, `|Lₙ^{(k)}(x)| ≤ C(n + k, k) e^{x/2}`
(DLMF 18.14.8 for integer parameters). -/
theorem abs_eval_laguerre_natCast_le (k n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(laguerre (k : ℝ) n).eval x| ≤ (n + k).choose k * Real.exp (x / 2) := by
  induction k generalizing n with
  | zero =>
    have h := TauCeti.norm_laguerre_le n n le_rfl x hx
    rw [sub_self, zero_div, Real.rpow_zero, div_self (Nat.cast_ne_zero.2 n.factorial_ne_zero),
      Real.sqrt_one, one_mul, one_mul, neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
      mul_one] at h
    simpa using h
  | succ k ih =>
    rw [Nat.cast_succ, ← sum_range_succ_laguerre, eval_finsetSum]
    calc |∑ j ∈ Finset.range (n + 1), (laguerre (k : ℝ) j).eval x|
        ≤ ∑ j ∈ Finset.range (n + 1), ((j + k).choose k : ℝ) * Real.exp (x / 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ih j)
      _ = (n + (k + 1)).choose (k + 1) * Real.exp (x / 2) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_add_choose, add_assoc]

end Polynomial
