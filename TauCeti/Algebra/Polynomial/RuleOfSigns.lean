/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
import TauCeti.Algebra.Polynomial.Coeff.List
import TauCeti.Data.List.SignVariations

/-!
# Coefficient criteria for sign variations

A polynomial with nonnegative coefficients has no sign variation. More generally, if every
coefficient after a positive one is nonnegative, there is at most one sign variation. These
criteria reduce bounds on sign variations to inequalities between coefficients.

Adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Normal.lean`.
-/

public section

namespace Polynomial

section SignVariations

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- A polynomial with nonnegative coefficients has no sign variation. -/
theorem signVariations_eq_zero_of_coeff_nonneg {P : R[X]} (h : ∀ i, 0 ≤ P.coeff i) :
    P.signVariations = 0 := by
  refine List.signVariations_eq_zero_of_forall_nonneg fun x hx => ?_
  obtain ⟨i, rfl⟩ := exists_eq_coeff_of_mem_coeffList hx
  exact h i

/-- If every coefficient of `P` after a positive one is nonnegative, then `P` has at most one
sign variation. -/
theorem signVariations_le_one_of_coeff_pos_imp_nonneg {P : R[X]}
    (h : ∀ k m, k ≤ m → 0 < P.coeff k → 0 ≤ P.coeff m) : P.signVariations ≤ 1 := by
  classical
  by_cases hP : P = 0
  · simp [hP, signVariations_zero]
  by_cases hpos : ∃ k, 0 < P.coeff k
  · set K := Nat.find hpos
    have hK : K ≤ P.natDegree + 1 := by
      by_contra hc
      exact (Nat.find_spec hpos).ne' (coeff_eq_zero_of_natDegree_lt (by omega))
    have hsplit : List.range (P.natDegree + 1) =
        List.range K ++ List.range' K (P.natDegree + 1 - K) := by
      have := List.range'_append_1 (s := 0) (m := K) (n := P.natDegree + 1 - K)
      rw [List.range_eq_range', List.range_eq_range']
      simpa [Nat.add_sub_cancel' hK] using this.symm
    rw [signVariations, coeffList_of_ne_zero hP, hsplit, List.reverse_append, List.map_append,
      List.signVariations_append]
    have h1 : (List.map P.coeff (List.range' K (P.natDegree + 1 - K)).reverse).signVariations =
        0 := by
      refine List.signVariations_eq_zero_of_forall_nonneg fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_reverse, List.mem_range'_1] at hm
      exact h K m hm.1 (Nat.find_spec hpos)
    have h2 : (List.map P.coeff (List.range K).reverse).signVariations = 0 := by
      refine List.signVariations_eq_zero_of_forall_nonpos fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_reverse, List.mem_range] at hm
      exact not_lt.1 (Nat.find_min hpos hm)
    rw [h1, h2]
    split <;> omega
  · push Not at hpos
    rw [signVariations]
    refine (List.signVariations_eq_zero_of_forall_nonpos fun x hx => ?_).trans_le zero_le_one
    obtain ⟨i, rfl⟩ := exists_eq_coeff_of_mem_coeffList hx
    exact hpos i

end SignVariations

end Polynomial
