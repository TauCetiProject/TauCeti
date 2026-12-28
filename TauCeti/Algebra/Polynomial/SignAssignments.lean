/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Algebra.Polynomial.Reverse.Truncation

/-!
# Generating polynomials of sign assignments

Weight a tuple of signs by a power of `-X` whose exponent is the number of positive signs.
Truncating strictly below half the length keeps the tuples with negative final sum.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- Truncating the generating function of a filtered set of sign assignments below degree `n / 2`
keeps exactly the terms from assignments with negative final partial sum. -/
theorem sum_neg_X_pow_card_filter_modByMonic {R : Type*} [Ring R] {n : ℕ}
    (p : (Fin n → ℤˣ) → Prop) [DecidablePred p] :
    (∑ s with p s, (-X : R[X]) ^ #{i | s i = 1}) %ₘ X ^ ((n + 1) / 2) =
      ∑ s with p s ∧ Fin.partialSum (fun i ↦ (s i : ℤ)) (Fin.last n) < 0,
        (-X) ^ #{i | s i = 1} := by
  ext k
  rw [coeff_modByMonic_X_pow_half, finsetSum_coeff, ← filter_filter, finsetSum_coeff,
    sum_filter (fun s : Fin n → ℤˣ ↦ Fin.partialSum (fun i ↦ (s i : ℤ)) (Fin.last n) < 0)]
  simp_rw [Fin.partialSum_last_units, neg_pow (X : R[X]), ← C_1 (R := R), ← C_neg, ← C_pow,
    coeff_C_mul_X_pow]
  by_cases hk : 2 * k < n
  · rw [ite_eq_left hk]
    refine sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hk, sum_eq_zero]
    intro s _
    split_ifs <;> first | rfl | omega

end TauCeti
