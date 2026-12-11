/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Algebra.Polynomial.LinearFactor
public import TauCeti.Data.List.SignVariations

/-! # Parity of the sign variations of a polynomial

The coefficient list `Polynomial.coeffList` runs from the leading coefficient down to the
constant one, so its first nonzero entry is the leading coefficient and its last nonzero entry
is the lowest nonzero coefficient `Polynomial.trailingCoeff`. Hence the number
`Polynomial.signVariations f` of sign variations of the coefficients of `f` is even exactly when
the lowest nonzero and the leading coefficient of `f` have the same sign.

For the product of linear factors `X - a` over a multiset of elements of an ordered ring, the
lowest nonzero coefficient has the sign `(-1) ^ m`, with `m` the number of positive `a`. Together
with the parity of the sign variations, this is the sign bookkeeping behind the parity part of
Descartes' rule of signs over a real closed field.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Section 2.2.1.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Read from the constant term up, the coefficient list of a nonzero polynomial starts with
`natTrailingDegree` zeros followed by `trailingCoeff`. This is the trailing counterpart of
`Polynomial.coeffList_eq_cons_leadingCoeff`. -/
theorem reverse_coeffList_eq_replicate_append {f : R[X]} (hf : f ≠ 0) :
    ∃ l, f.coeffList.reverse = List.replicate f.natTrailingDegree 0 ++ f.trailingCoeff :: l := by
  obtain ⟨k, hk⟩ : ∃ k, f.natDegree + 1 = f.natTrailingDegree + (k + 1) :=
    ⟨f.natDegree - f.natTrailingDegree, by have := natTrailingDegree_le_natDegree f; omega⟩
  rw [coeffList_of_ne_zero hf, hk]
  simp only [List.map_reverse, List.reverse_reverse, List.range_add, List.range_succ_eq_map,
    List.map_append, List.map_cons]
  refine ⟨_, congrArg₂ (· ++ ·) (List.eq_replicate_iff.mpr ⟨by simp, ?_⟩) rfl⟩
  simpa using fun i => coeff_eq_zero_of_lt_natTrailingDegree

variable [LinearOrder R]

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
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨l, hl⟩ := reverse_coeffList_eq_replicate_append hf
  rw [← List.firstSign_reverse, hl]
  simp [List.firstSign_append, List.firstSign_eq_zero_iff, hf]

/-- **Parity of the sign variations.** A polynomial has an even number of sign variations in its
coefficients exactly when its lowest nonzero and its leading coefficient have the same sign. -/
theorem even_signVariations_iff_sign_trailingCoeff_eq_sign_leadingCoeff (f : R[X]) :
    Even f.signVariations ↔ SignType.sign f.trailingCoeff = SignType.sign f.leadingCoeff := by
  rw [signVariations, List.even_signVariations_iff_firstSign_eq_lastSign, firstSign_coeffList,
    lastSign_coeffList, eq_comm]

end Semiring

section OrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The lowest nonzero coefficient of `∏ (X - a)` over a multiset of elements of an ordered ring
has the sign `(-1) ^ m`, where `m` is the number of positive elements, counted with
multiplicity. -/
theorem sign_trailingCoeff_multiset_prod_X_sub_C (s : Multiset R) :
    SignType.sign (s.map fun a => X - C a).prod.trailingCoeff = (-1) ^ s.countP (0 < ·) := by
  induction s using Multiset.induction_on with
  | empty => simp [trailingCoeff_eq_coeff_zero]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, trailingCoeff_mul, sign_mul, ih,
      Multiset.countP_cons]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · simp [trailingCoeff_X_sub_C ha.ne, ha.not_gt, sign_pos (neg_pos.mpr ha)]
    · rw [C_0, sub_zero, ← pow_one X, trailingCoeff_X_pow]
      simp
    · simp [trailingCoeff_X_sub_C ha.ne', ha, sign_neg (neg_neg_iff_pos.mpr ha), pow_succ]

end OrderedCommRing

end Polynomial
