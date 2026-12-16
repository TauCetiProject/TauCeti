/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.Lah
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The exponential generating function of the Lah numbers

For fixed `k`, the Lah numbers `L(n, k)` have the exponential generating function
`∑ₙ L(n, k) Xⁿ / n! = (X / (1 - X))ᵏ / k!`. Here `X / (1 - X)` is written as the power series
`X * PowerSeries.mk 1`, the product of `X` with the geometric series.

## Main results

* `TauCeti.egf_lah`: `k! • egf (L(·, k)) = (X * mk 1) ^ k`.

## References

* Ch. A. Charalambides, *Enumerative Combinatorics*, Theorem 8.14, (8.47), at `s = -1`.
-/

public section

namespace TauCeti

open PowerSeries

open scoped Nat

/-- 6.4: `k! ∑ₙ L(n, k) Xⁿ/n! = (X/(1 - X))ᵏ` (Charalambides, Theorem 8.14, (8.47), at
`s = -1`). -/
theorem egf_lah {A : Type*} [CommRing A] [Algebra ℚ A] (k : ℕ) :
    (k.factorial : ℚ) • egf (fun n => (Nat.lah n k : A)) =
      (PowerSeries.X * PowerSeries.mk 1) ^ k := by
  ext n
  rw [PowerSeries.coeff_smul, coeff_egf]
  cases k with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k =>
    rw [mul_pow, mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
    cases n with
    | zero => simp
    | succ m =>
      have key : ((k + 1).factorial : ℚ) •
          (algebraMap ℚ A (1 / (m + 1)!) * (Nat.lah (m + 1) (k + 1) : A)) = (m.choose k : A) := by
        have h : (Nat.lah (m + 1) (k + 1) : ℚ) * ((k + 1)! : ℚ) =
            (m.choose k : ℚ) * ((m + 1)! : ℚ) := mod_cast Nat.lah_succ_succ_mul_factorial m k
        have hm : (((m + 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [Algebra.smul_def, ← map_natCast (algebraMap ℚ A) (Nat.lah (m + 1) (k + 1)), ← map_mul,
          ← map_mul, ← map_natCast (algebraMap ℚ A) (m.choose k)]
        congr 1
        field_simp
        linear_combination h
      rw [key]
      split_ifs with hkm
      · rw [coeff_mk, Nat.add_sub_add_right, Nat.add_sub_cancel' (Nat.le_of_succ_le_succ hkm)]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end TauCeti
