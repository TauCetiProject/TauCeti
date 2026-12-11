/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Ordinary generating function for Stirling numbers of the second kind

The row recurrence becomes a relation between the generating functions of consecutive
columns. Multiplying by one linear factor at each step clears the denominator.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., (1.94c).
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (7.47).
-/

public section

open Finset

namespace PowerSeries

/-- The ordinary generating function of column `k` of the second-kind Stirling triangle,
with the denominator cleared. -/
theorem mk_stirlingSecond_mul_prod {R : Type*} [CommRing R] (k : ℕ) :
    mk (fun n => (Nat.stirlingSecond n k : R)) *
      ∏ j ∈ Icc 1 k, (1 - (j : PowerSeries R) * X) = X ^ k := by
  induction k with
  | zero =>
    rw [Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)), prod_empty, mul_one, pow_zero]
    ext n
    cases n <;> simp [coeff_one]
  | succ k ih =>
    have step : mk (fun n => (Nat.stirlingSecond n (k + 1) : R)) *
        (1 - ((k + 1 : ℕ) : PowerSeries R) * X) =
        mk (fun n => (Nat.stirlingSecond n k : R)) * X := by
      rw [mul_sub, mul_one, ← mul_assoc]
      ext n
      cases n with
      | zero => simp
      | succ n =>
        rw [map_sub, coeff_succ_mul_X, coeff_succ_mul_X, coeff_mul_natCast]
        simp [Nat.stirlingSecond_succ_succ, mul_comm]
    rw [prod_Icc_succ_top (by omega), ← mul_assoc, mul_right_comm, step, mul_right_comm, ih,
      pow_succ]

end PowerSeries
