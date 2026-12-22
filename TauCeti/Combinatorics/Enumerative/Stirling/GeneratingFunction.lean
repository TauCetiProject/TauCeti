/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Ordinary generating function for Stirling numbers of the second kind

Over any commutative ring, the ordinary generating function of column `k` satisfies
`(∑ₙ S(n, k) Xⁿ) (1 - X) ⋯ (1 - kX) = Xᵏ`, where `S(n, k)` denotes the Stirling number
of the second kind. This identity supplies the starting point for the complete homogeneous
symmetric polynomial formula `S(n + k, k) = h_n(1, …, k)`. Deriving that formula also requires
inverting the linear factors and extracting the coefficient of degree `n + k`.

Mathlib's `PowerSeries.eq_shift_mul_X_add_const` splits off the constant term of each column's
series. For column `k + 1` that term vanishes. The recurrence `Nat.stirlingSecond_succ_succ`
identifies the shifted series and hence gives the one-factor identity relating columns `k`
and `k + 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., (1.94c).
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (7.47).
-/

public section

open Finset PowerSeries

namespace Nat

/-- The ordinary generating function of column `k` of the second-kind Stirling triangle,
with the denominator cleared. -/
theorem mk_stirlingSecond_mul_prod {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n => (stirlingSecond n k : R)) *
      ∏ j ∈ Icc 1 k, (1 - (j : PowerSeries R) * PowerSeries.X) = PowerSeries.X ^ k := by
  induction k with
  | zero =>
    rw [Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)), prod_empty, mul_one, pow_zero]
    ext n
    cases n <;> simp [coeff_one]
  | succ k ih =>
    set next : PowerSeries R := mk (fun n => (stirlingSecond n (k + 1) : R)) with hnext
    set prev : PowerSeries R := mk (fun n => (stirlingSecond n k : R)) with hprev
    have hcoeff :
        mk (fun n => coeff (n + 1) next) = prev + next * ((k + 1 : ℕ) : PowerSeries R) := by
      ext n
      simp only [hnext, hprev, map_add, coeff_mul_natCast, coeff_mk, stirlingSecond_succ_succ]
      push_cast
      ac_rfl
    have hshift : next = (prev + next * ((k + 1 : ℕ) : PowerSeries R)) * X := by
      calc
        _ = mk (fun n => coeff (n + 1) next) * X + C (constantCoeff next) :=
          eq_shift_mul_X_add_const _
        _ = _ := by
          rw [hcoeff]
          simp [hnext]
    have step : next * (1 - ((k + 1 : ℕ) : PowerSeries R) * X) = prev * X := by
      rw [mul_sub, mul_one, ← mul_assoc]
      exact sub_eq_of_eq_add (by simpa only [add_mul] using hshift)
    rw [prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
    set P := ∏ j ∈ Icc 1 k, (1 - (j : PowerSeries R) * X)
    calc
      _ = (next * (1 - ((k + 1 : ℕ) : PowerSeries R) * X)) * P := by ac_rfl
      _ = (prev * X) * P := by rw [step]
      _ = (prev * P) * X := by ac_rfl
      _ = _ := by rw [ih, pow_succ]

end Nat
