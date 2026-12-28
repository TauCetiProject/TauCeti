/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.BigOperators.Intervals

/-!
# The balanced geometric sum of Laurent polynomials

For the Laurent variable `T`, the sum `T^{-2n} + T^{-2n+2} + ⋯ + T^{2n}` is the balanced quantum
integer `[2n + 1]_T`. This file proves that multiplying it by `T - T⁻¹` telescopes to
`T^{2n+1} - T^{-(2n+1)}`, over any coefficient ring. Evaluating `T` at a unit gives the same
identity for the powers of that unit.

## Main results

* `LaurentPolynomial.T_one_sub_T_neg_one_mul_sum_Icc_T`:
  `(T - T⁻¹) ∑_{i=-n}^{n} T^{2i} = T^{2n+1} - T^{-(2n+1)}`.
-/

public section

open Finset

namespace LaurentPolynomial

/-- **The balanced geometric sum telescopes**:
`(T - T⁻¹) ∑_{i=-n}^{n} T^{2i} = T^{2n+1} - T^{-(2n+1)}`. -/
theorem T_one_sub_T_neg_one_mul_sum_Icc_T {R : Type*} [Ring R] (n : ℕ) :
    (T 1 - T (-1) : R[T;T⁻¹]) * ∑ i ∈ Icc (-(n : ℤ)) n, T (2 * i) =
      T (2 * n + 1) - T (-(2 * n + 1)) := by
  have hsum : ∑ i ∈ Icc (-(n : ℤ)) n, (T (2 * i) : R[T;T⁻¹]) =
      T (-(2 * n)) * ∑ k ∈ range (2 * n + 1), T 2 ^ k := by
    rw [sum_Icc_neg_natCast_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [T_pow, ← T_add]
    congr 1
    ring
  have hfac : (T 1 - T (-1) : R[T;T⁻¹]) = T (-1) * (T 2 - 1) := by
    rw [mul_sub, ← T_add, mul_one]
    norm_num
  rw [hsum, hfac, ← mul_assoc, mul_assoc (T (-1)), ← T_mul, ← mul_assoc, mul_assoc,
    mul_geom_sum, T_pow, ← T_add, mul_sub, mul_one, ← T_add]
  congr 2 <;> push_cast <;> ring

end LaurentPolynomial
