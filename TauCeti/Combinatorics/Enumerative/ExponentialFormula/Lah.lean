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
# Exponential generating functions of the Lah numbers

For fixed `k`, the Lah numbers `L(n, k)` have the exponential generating function
`∑ₙ L(n, k) Xⁿ / n! = (X / (1 - X))ᵏ / k!`. Here `X / (1 - X)` is written as the power series
`X * PowerSeries.mk 1`, the product of `X` with the geometric series.

Summing over `k` with weights `yᵏ` gives the bivariate generating function
`∑ₙ (∑ₖ L(n, k) yᵏ) Xⁿ / n! = exp (y X / (1 - X))` of the row polynomials. Since `L(n, k)` counts
the partitions of an `n`-element set into `k` linearly ordered blocks
(`Finset.card_withBlockOrders_eq_lah`), the series at `y = 1`, which is `exp (X / (1 - X))`, is the
exponential generating function of the number of all partitions of an `n`-element set into linearly
ordered blocks.

## Main results

* `TauCeti.egf_lah`: `k! • egf (L(·, k)) = (X * mk 1) ^ k`, over every semiring that is a
  `ℚ`-algebra.
* `TauCeti.egf_sum_lah_mul_pow`: `egf (∑ₖ L(·, k) yᵏ) = exp (y • (X * mk 1))`, over every
  commutative ring that is a `ℚ`-algebra.

## References

* Ch. A. Charalambides, *Enumerative Combinatorics*, Theorem 8.14, (8.47), at `s = -1`.
* L. Comtet, *Advanced Combinatorics*, revised and enlarged edition, Reidel, 1974, Theorem 3.3B,
  [3j], p. 135.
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
      -- After multiplying by `(m + 1)!`, this is `L(m + 1, k + 1) * (k + 1)! = C(m, k) * (m + 1)!`.
      have hm : (((m + 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hegf := factorial_mul_coeff_egf (fun n => (Nat.lah n (k + 1) : ℚ)) (m + 1)
      have hlah := congrArg (Nat.cast (R := ℚ)) (Nat.lah_succ_succ_mul_factorial m k)
      push_cast at hlah
      rw [coeff_succ_X_mul_mk_one_pow_succ]
      refine mul_left_cancel₀ hm ?_
      linear_combination ((k + 1)! : ℚ) * hegf + hlah

/-- **Bivariate generating function of the Lah numbers** (Comtet, Theorem 3.3B, [3j]):
`∑ₙ (∑ₖ L(n, k) yᵏ) Xⁿ/n! = exp (y X/(1 - X))`. -/
theorem egf_sum_lah_mul_pow {A : Type*} [CommRing A] [Algebra ℚ A] (y : A) :
    egf (fun n => ∑ k ∈ Finset.range (n + 1), (Nat.lah n k : A) * y ^ k) =
      (exp A).subst (y • (PowerSeries.X * PowerSeries.mk 1 : A⟦X⟧)) :=
  egf_sum_mul_pow_eq_exp (fun n k => (Nat.lah n k : A)) _ (by simp) egf_lah y

end TauCeti
