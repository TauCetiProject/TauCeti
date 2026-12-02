/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import TauCeti.NumberTheory.ArithmeticStatistics.LocalDiscriminant.PMaximal

/-!
# Examples of `p`-maximal polynomials

Linear polynomials are `p`-maximal, `X ^ 2` is never `p`-maximal, and `X ^ 2 - 3` is `3`-maximal
although `3` divides its discriminant `12`: `p`-maximality is strictly weaker than a unit
discriminant. Three quarters of the pairs of residues modulo `4` are the lower coefficients of a
`2`-maximal monic quadratic.
-/

open Polynomial

namespace TauCeti

-- Every monic linear polynomial is `p`-maximal.
example : Polynomial.IsPMaximal 2 (X + C 5) :=
  have := Fact.mk Nat.prime_two
  Polynomial.isPMaximal_of_natDegree_le_one (monic_X_add_C 5) (by compute_degree!)

-- `X ^ 2` lies in `(p ^ 2, p * X, X ^ 2)`, so it is not `p`-maximal at any prime.
example (p : ℕ) [Fact p.Prime] : ¬ Polynomial.IsPMaximal p (X ^ 2) := fun h =>
  Polynomial.isPMaximal_iff.mp h X monic_X (by simpa using irreducible_X)
    (Ideal.subset_span (by simp))

-- `X ^ 2 - 3 = X ^ 2 * 1 + 3 * (-1)` with `X` coprime to `-1` modulo `3`, so `X ^ 2 - 3` is
-- `3`-maximal, although `3` divides its discriminant `12`.
example : Polynomial.IsPMaximal 3 (X ^ 2 - 3) ∧ (3 : ℤ) ∣ (X ^ 2 - 3 : ℤ[X]).discr := by
  have := Fact.mk Nat.prime_three
  refine ⟨?_, ?_⟩
  · have h := (Polynomial.isPMaximal_sq_mul_add_C_mul_iff (p := 3) (E := X) (D := 1) (S := -1)
      (by simp)).mpr (by simpa using isCoprime_one_right.neg_right)
    convert h using 1
    simp only [mul_one, mul_neg, Nat.cast_ofNat, map_ofNat]
    ring
  · rw [discr_of_degree_eq_two (by compute_degree!)]
    simp

-- Three quarters of the pairs of residues modulo `4` give a `2`-maximal monic quadratic.
example : pMaximalProportion 2 2 = 3 / 4 := by
  rw [pMaximalProportion_eq_one_sub_one_div_sq (p := 2) le_rfl (by exact Nat.prime_two)]
  norm_num

end TauCeti
