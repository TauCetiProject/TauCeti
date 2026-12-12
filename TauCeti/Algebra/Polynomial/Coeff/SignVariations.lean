/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Data.List.SignVariations.Basic

/-!
# Sign variations of a polynomial and the signs of its coefficients

The number of sign variations of a polynomial depends only on the signs of its coefficients
(`Polynomial.signVariations_congr`), and a polynomial with nonnegative coefficients has none
(`Polynomial.signVariations_eq_zero_of_forall_coeff_nonneg`).
-/

public section

open SignType

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The sign variations of a polynomial depend only on the signs of its coefficients. -/
theorem signVariations_congr {S : Type*} [Semiring S] [LinearOrder S] {p : R[X]} {q : S[X]}
    (h : ∀ k, sign (p.coeff k) = sign (q.coeff k)) :
    p.signVariations = q.signVariations := by
  have hz (k : ℕ) : p.coeff k = 0 ↔ q.coeff k = 0 := by
    rw [← sign_eq_zero_iff, h k, sign_eq_zero_iff]
  rcases eq_or_ne p 0 with rfl | hp
  · obtain rfl : q = 0 := by
      ext k
      simpa using (hz k).mp (coeff_zero k)
    rw [signVariations_zero, signVariations_zero]
  have hq : q ≠ 0 := fun hq ↦ hp (by ext k; simpa [hq] using (hz k).mpr)
  have hdeg : p.natDegree = q.natDegree := le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hN ↦ (hz _).mpr (coeff_eq_zero_of_natDegree_lt hN))
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hN ↦ (hz _).mp (coeff_eq_zero_of_natDegree_lt hN))
  rw [signVariations, signVariations, coeffList_of_ne_zero hp, coeffList_of_ne_zero hq, hdeg]
  exact List.signVariations_congr (by simp only [List.map_map, Function.comp_def, h])

/-- A polynomial whose coefficients are all nonnegative has no sign variation. -/
theorem signVariations_eq_zero_of_forall_coeff_nonneg {p : R[X]} (h : ∀ k, 0 ≤ p.coeff k) :
    p.signVariations = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact signVariations_zero R
  rw [signVariations, coeffList_of_ne_zero hp]
  exact List.signVariations_eq_zero_of_forall_nonneg fun x hx ↦ by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact h k

end Semiring

end Polynomial
