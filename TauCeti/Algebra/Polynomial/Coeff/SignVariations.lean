/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Data.List.SignVariations

/-!
# Sign variations of the coefficients of a polynomial

Mathlib's `Polynomial.signVariations p` counts the sign changes in `Polynomial.coeffList p`, the
coefficients from the leading one down. This file reads it off any list of coefficients of
degree at most `N ≥ natDegree p` in increasing degree, which is how sign variations are computed
from a coefficient formula, and deduces that a strictly monotone ring homomorphism keeps them.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The sign variations of a polynomial of degree at most `N` are those of its coefficients of
degree at most `N`, listed in increasing degree. -/
theorem signVariations_eq_signVariations_map_coeff_range {p : R[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) :
    p.signVariations = ((List.range (N + 1)).map p.coeff).signVariations := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [signVariations_zero, List.signVariations_eq_zero_of_forall_eq_zero (by simp)]
  obtain ⟨m, rfl⟩ : ∃ m, N = p.natDegree + m := ⟨N - p.natDegree, by omega⟩
  -- The coefficients up to `N` are those up to the degree, then a tail of zeros.
  set tail := (List.range m).map fun k => p.coeff (p.natDegree + 1 + k) with htail_def
  have hsplit : (List.range (p.natDegree + m + 1)).map p.coeff =
      (List.range (p.natDegree + 1)).map p.coeff ++ tail := by
    rw [Nat.add_right_comm, List.range_add, List.map_append, List.map_map, htail_def]
    rfl
  have htail : ∀ x ∈ tail, x = 0 := by
    simp only [htail_def, List.mem_map]
    rintro _ ⟨k, -, rfl⟩
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hsplit, List.signVariations_append, List.signVariations_eq_zero_of_forall_eq_zero htail,
    List.firstSign_eq_zero_iff.mpr htail, signVariations, coeffList_of_ne_zero hp0,
    List.map_reverse, List.signVariations_reverse]
  simp

/-- A strictly monotone ring homomorphism of linearly ordered semirings keeps the sign variations
of a polynomial. -/
theorem signVariations_map {S : Type*} [Semiring S] [LinearOrder S] {φ : R →+* S}
    (hφ : StrictMono φ) (p : R[X]) :
    (p.map φ).signVariations = p.signVariations := by
  have hdeg := natDegree_map_eq_of_injective hφ.injective p
  rw [signVariations_eq_signVariations_map_coeff_range hdeg.le,
    signVariations_eq_signVariations_map_coeff_range le_rfl,
    ← List.signVariations_map hφ.sign_comp, List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ => coeff_map φ i)

end Semiring

end Polynomial
