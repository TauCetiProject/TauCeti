/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.Lah
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst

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
    have hmap := congrArg (map (algebraMap ℚ A)) h
    simpa [Algebra.smul_def] using hmap
  ext n
  rw [PowerSeries.coeff_smul, smul_eq_mul]
  cases k with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k =>
    cases n with
    | zero => simp
    | succ m =>
      -- Multiply by `(m + 1)!`, which `factorial_mul_coeff_egf` absorbs on the left.
      have hm : (((m + 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      refine mul_left_cancel₀ hm ?_
      rw [mul_left_comm, factorial_mul_coeff_egf, coeff_succ_X_mul_mk_one_pow_succ, mul_comm,
        mul_comm ((m + 1)! : ℚ)]
      exact mod_cast Nat.lah_succ_succ_mul_factorial m k

end TauCeti
