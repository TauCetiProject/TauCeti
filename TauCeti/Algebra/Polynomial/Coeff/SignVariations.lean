/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Data.List.SignVariations
import TauCeti.Algebra.Polynomial.Coeff.List

/-!
# Sign variations of a polynomial and the signs of its coefficients

Mathlib's `Polynomial.signVariations p` counts the sign changes in `Polynomial.coeffList p`, the
coefficients from the leading one down. The number of sign variations depends only on the signs
of the coefficients (`Polynomial.signVariations_congr`), so a strictly monotone ring homomorphism
keeps it (`Polynomial.signVariations_map`), and a polynomial with nonnegative coefficients has
none (`Polynomial.signVariations_eq_zero_of_forall_coeff_nonneg`); if every coefficient after a
positive one is nonnegative, there is at most one
(`Polynomial.signVariations_le_one_of_coeff_pos_imp_nonneg`). The sign variations can also be
read off any list of coefficients of degree at most `N ≥ natDegree p` in increasing degree
(`Polynomial.signVariations_eq_signVariations_map_coeff_range`), which is how they are computed
from a coefficient formula.

`Polynomial.signVariations_le_one_of_coeff_pos_imp_nonneg` is adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, file `POLY/RealRoots/Normal.lean`.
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

/-- A strictly monotone ring homomorphism of linearly ordered semirings keeps the sign variations
of a polynomial. -/
theorem signVariations_map {S : Type*} [Semiring S] [LinearOrder S] {φ : R →+* S}
    (hφ : StrictMono φ) (p : R[X]) :
    (p.map φ).signVariations = p.signVariations :=
  (signVariations_congr fun k ↦ by rw [coeff_map, hφ.sign_comp]).symm

/-- A polynomial whose coefficients are all nonnegative has no sign variation. -/
theorem signVariations_eq_zero_of_forall_coeff_nonneg {p : R[X]} (h : ∀ k, 0 ≤ p.coeff k) :
    p.signVariations = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact signVariations_zero R
  rw [signVariations, coeffList_of_ne_zero hp]
  exact List.signVariations_eq_zero_of_forall_nonneg fun x hx ↦ by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact h k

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

end Semiring

end Polynomial
