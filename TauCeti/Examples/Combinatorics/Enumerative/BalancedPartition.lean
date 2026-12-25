/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Balanced
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Regression examples: the number of 2-partitions of small sets

The exponential formula `TauCeti.powFactorialEGF_card_balanced_finpartition` determines the number
of partitions of `Fin 2 × Fin n` whose blocks have equally many points in both slices. For
`n = 1, 2, 3` there are `1`, `3` and `16` of them. By block sizes, `3 = 2 + 1` and `16 = 6 + 9 + 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5, Example 5.5.2(d) and
  Corollary 5.5.5.
-/

open Finset PowerSeries TauCeti
open scoped Nat

example (q : ℕ → ℕ) (hq : ∀ n, q n = #{P : Finpartition (univ : Finset (Fin 2 × Fin n)) |
    ∀ B ∈ P.parts, ∀ j j', #{x ∈ B | x.1 = j} = #{x ∈ B | x.1 = j'}}) :
    q 1 = 1 ∧ q 2 = 3 ∧ q 3 = 16 := by
  have h (n : ℕ) : (q n : ℚ) = (n ! : ℚ) ^ 2 * ∑ k ∈ range (n + 1), 1 / (k ! : ℚ) *
      coeff n (powFactorialEGF 2 (fun m => if m = 0 then (0 : ℚ) else 1) ^ k) := by
    rw [← factorial_pow_mul_coeff_powFactorialEGF 2 (fun n => (q n : ℚ)) n]
    simp only [hq]
    rw [powFactorialEGF_card_balanced_finpartition, coeff_subst_eq_sum_range _ (by simp)]
    simp
  simp only [← Nat.cast_inj (R := ℚ), h]
  norm_num [sum_range_succ, coeff_one, pow_succ, coeff_mul, Nat.antidiagonal_succ, Nat.factorial]
