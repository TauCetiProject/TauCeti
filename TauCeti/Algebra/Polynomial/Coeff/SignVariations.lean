/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Algebra.Polynomial.Coeff.List
public import TauCeti.Data.List.SignVariations.Basic

/-!
# Sign variations of a polynomial and the signs of its coefficients

Mathlib's `Polynomial.signVariations p` counts the sign changes in `Polynomial.coeffList p`, the
coefficients from the leading one down. The number of sign variations depends only on the signs
of the coefficients (`Polynomial.signVariations_congr`), so a strictly monotone ring homomorphism
keeps it (`Polynomial.signVariations_map`), and a polynomial with nonnegative coefficients has
none (`Polynomial.signVariations_eq_zero_of_forall_coeff_nonneg`). There is at most one sign
variation if every coefficient of higher degree than a positive coefficient is nonnegative
(`Polynomial.signVariations_le_one_of_coeff_pos_imp_nonneg`). The sign variations can also be
read off any list of coefficients of degree at most `N ≥ natDegree p` in increasing degree
(`Polynomial.signVariations_eq_signVariations_map_coeff_range`), which is how they are computed
from a coefficient formula. Over an ordered ring, coefficients that are nonpositive below some
degree and nonnegative from it on give at most one sign variation
(`Polynomial.signVariations_le_one_of_coeff_nonpos_of_coeff_nonneg`).

`Polynomial.signVariations_le_one_of_coeff_pos_imp_nonneg` is adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, file `POLY/RealRoots/Normal.lean`.

A nonzero polynomial has fewer sign variations than nonzero coefficients
(`Polynomial.signVariations_lt_card_support`). By Descartes' rule of signs the same bound holds
for positive roots counted with multiplicity (`Polynomial.roots_countP_pos_lt_card_support`).

The first and last nonzero entries of `Polynomial.coeffList` have the signs of the leading
and trailing coefficients (`Polynomial.firstSign_coeffList`, `Polynomial.lastSign_coeffList`).
Thus the number of sign variations is even exactly when those coefficient signs agree
(`Polynomial.even_signVariations_iff_sign_trailingCoeff_eq_sign_leadingCoeff`).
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

/-- If each positive coefficient of `P` has only nonnegative coefficients at higher degrees,
then `P` has at most one sign variation. -/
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
    simp only [signVariations, coeffList_of_ne_zero hP, hsplit, List.reverse_append,
      List.map_append, List.signVariations_append]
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

/-- The first nonzero entry of the coefficient list of a polynomial, read from the top, is its
leading coefficient, so the list has the leading sign of `leadingCoeff`. -/
@[simp]
theorem firstSign_coeffList (f : R[X]) :
    f.coeffList.firstSign = SignType.sign f.leadingCoeff := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨l, hl⟩ := coeffList_eq_cons_leadingCoeff hf
  rw [hl, List.firstSign_cons_of_ne_zero _ (leadingCoeff_ne_zero.mpr hf)]

/-- The last nonzero entry of the coefficient list of a polynomial, read from the top, is its
lowest nonzero coefficient, so the list has the trailing sign of `trailingCoeff`. -/
@[simp]
theorem lastSign_coeffList (f : R[X]) :
    f.coeffList.lastSign = SignType.sign f.trailingCoeff := by
  rw [← List.firstSign_reverse, reverse_coeffList]
  simp [List.firstSign_append, List.firstSign_eq_zero_iff, firstSign_coeffList,
    reverse_leadingCoeff]

/-- **Parity of the sign variations.** A polynomial has an even number of sign variations in its
coefficients exactly when its lowest nonzero and its leading coefficient have the same sign. -/
theorem even_signVariations_iff_sign_trailingCoeff_eq_sign_leadingCoeff (f : R[X]) :
    Even f.signVariations ↔ SignType.sign f.trailingCoeff = SignType.sign f.leadingCoeff := by
  rw [signVariations, List.even_signVariations_iff_firstSign_eq_lastSign, firstSign_coeffList,
    lastSign_coeffList, eq_comm]

/-- A nonzero polynomial has fewer sign variations than monomials. -/
theorem signVariations_lt_card_support {p : R[X]}
    (hp : p ≠ 0) : p.signVariations < p.support.card := by
  induction h : p.support.card generalizing p with
  | zero => exact absurd (card_support_eq_zero.1 h) hp
  | succ n ih =>
    rcases eq_or_ne p.eraseLead 0 with h0 | h0
    · rw [← p.eraseLead_add_monomial_natDegree_leadingCoeff, h0, zero_add]
      simp
    · have hcard := card_support_eraseLead' h
      exact p.signVariations_le_eraseLead_succ.trans_lt (Nat.succ_lt_succ (ih h0 hcard))

end Semiring

section Ring

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A polynomial whose coefficients are nonpositive below some degree `m` and nonnegative from
degree `m` on has at most one sign variation. -/
theorem signVariations_le_one_of_coeff_nonpos_of_coeff_nonneg {p : R[X]} {m : ℕ}
    (hlt : ∀ i < m, p.coeff i ≤ 0) (hge : ∀ i, m ≤ i → 0 ≤ p.coeff i) :
    p.signVariations ≤ 1 := by
  set N := max m p.natDegree
  rw [signVariations_eq_signVariations_map_coeff_range (le_max_right m p.natDegree),
    show N + 1 = m + (N + 1 - m) by omega, List.range_add, List.map_append,
    List.signVariations_append]
  -- the coefficients below `m` and those from `m` on have no sign variation
  have h₁ : ((List.range m).map p.coeff).signVariations = 0 := by
    rw [← List.signVariations_map_mul_left _ (neg_ne_zero.2 one_ne_zero)]
    refine List.signVariations_eq_zero_of_forall_nonneg fun y hy ↦ ?_
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    simpa using hlt i hi
  have h₂ : (((List.range (N + 1 - m)).map (m + ·)).map p.coeff).signVariations = 0 := by
    refine List.signVariations_eq_zero_of_forall_nonneg fun y hy ↦ ?_
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact hge _ (by omega)
  rw [h₁, h₂]
  split_ifs <;> simp

end Ring

section CommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonzero polynomial over a linearly ordered domain has fewer positive roots, counted with
multiplicity, than monomials. -/
theorem roots_countP_pos_lt_card_support {p : R[X]} (hp : p ≠ 0) :
    p.roots.countP (0 < ·) < p.support.card :=
  p.roots_countP_pos_le_signVariations.trans_lt (signVariations_lt_card_support hp)

end CommRing

end Polynomial
