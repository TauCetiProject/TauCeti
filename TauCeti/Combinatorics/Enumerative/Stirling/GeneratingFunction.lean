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
of the second kind. Each linear factor has constant coefficient one. Inverting the factors
and extracting coefficients of degree `n + k` gives the complete homogeneous symmetric
polynomial of degree `n` evaluated at `1, …, k`.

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
  let F (k : ℕ) : PowerSeries R := mk (fun n => (stirlingSecond n k : R))
  change F k * ∏ j ∈ Icc 1 k, (1 - (j : PowerSeries R) * X) = X ^ k
  induction k with
  | zero =>
    rw [Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)), prod_empty, mul_one, pow_zero]
    ext n
    cases n <;> simp [F, coeff_one]
  | succ k ih =>
    have hcoeff :
        mk (fun n => coeff (n + 1) (F (k + 1))) =
          F k + F (k + 1) * ((k + 1 : ℕ) : PowerSeries R) := by
      ext n
      simp only [F, map_add, coeff_mul_natCast, coeff_mk, stirlingSecond_succ_succ]
      push_cast
      ac_rfl
    have hshift : F (k + 1) = (F k + F (k + 1) * ((k + 1 : ℕ) : PowerSeries R)) * X := by
      calc
        _ = mk (fun n => coeff (n + 1) (F (k + 1))) * X + C (constantCoeff (F (k + 1))) :=
          eq_shift_mul_X_add_const _
        _ = _ := by
          rw [hcoeff]
          simp [F]
    have step :
        F (k + 1) * (1 - ((k + 1 : ℕ) : PowerSeries R) * X) = F k * X := by
      rw [mul_sub, mul_one, ← mul_assoc]
      exact sub_eq_of_eq_add (by simpa only [add_mul] using hshift)
    rw [prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
    let P := ∏ j ∈ Icc 1 k, (1 - (j : PowerSeries R) * X)
    change F (k + 1) * (P * (1 - ((k + 1 : ℕ) : PowerSeries R) * X)) = _
    calc
      _ = (F (k + 1) * (1 - ((k + 1 : ℕ) : PowerSeries R) * X)) * P := by ac_rfl
      _ = (F k * X) * P := by rw [step]
      _ = (F k * P) * X := by ac_rfl
      _ = _ := by rw [ih, pow_succ]

end Nat
