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

* `TauCeti.egf_lah`: `k! • egf (L(·, k)) = (X * mk 1) ^ k`, over every semiring that is a
  `ℚ`-algebra.

## References

* Ch. A. Charalambides, *Enumerative Combinatorics*, Theorem 8.14, (8.47), at `s = -1`.
-/

public section

namespace TauCeti

open PowerSeries

open scoped Nat

/-- The exponential generating function of the Lah numbers:
`k! ∑ₙ L(n, k) Xⁿ/n! = (X/(1 - X))ᵏ` (Charalambides, Theorem 8.14, (8.47), at `s = -1`). -/
theorem egf_lah {A : Type*} [Semiring A] [Algebra ℚ A] (k : ℕ) :
    (k.factorial : ℚ) • egf (fun n => (Nat.lah n k : A)) =
      (PowerSeries.X * PowerSeries.mk 1) ^ k := by
  -- The identity over `ℚ` maps to `A` along `algebraMap ℚ A`.
  suffices h : (k.factorial : ℚ) • egf (fun n => (Nat.lah n k : ℚ)) =
      (PowerSeries.X * PowerSeries.mk 1) ^ k by
    have hmk : map (algebraMap ℚ A) (mk 1) = mk 1 := by
      ext n
      simp
    have hmap := congrArg (map (algebraMap ℚ A)) h
    rw [map_pow, map_mul, map_X, hmk] at hmap
    rw [← hmap]
    ext n
    simp [Algebra.smul_def]
  ext n
  rw [PowerSeries.coeff_smul, coeff_egf, smul_eq_mul, show algebraMap ℚ ℚ = RingHom.id ℚ from rfl,
    RingHom.id_apply]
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
      have key : ((k + 1).factorial : ℚ) * (1 / (m + 1)! * (Nat.lah (m + 1) (k + 1) : ℚ)) =
          (m.choose k : ℚ) := by
        have h : (Nat.lah (m + 1) (k + 1) : ℚ) * ((k + 1)! : ℚ) =
            (m.choose k : ℚ) * ((m + 1)! : ℚ) := mod_cast Nat.lah_succ_succ_mul_factorial m k
        have hm : (((m + 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
        linear_combination h
      rw [key]
      split_ifs with hkm
      · rw [coeff_mk, Nat.add_sub_add_right, Nat.add_sub_cancel' (Nat.le_of_succ_le_succ hkm)]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end TauCeti
