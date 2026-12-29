/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Normalizing polynomials

Over a commutative ring `R` without zero divisors carrying a `NormalizationMonoid`, `normalize p`
is `p` times a unit constant, so it has the same degree as `p`. Mathlib states this
(`Polynomial.degree_normalize`, `Polynomial.natDegree_normalize`) only over a field; here it is
proved for any such ring, for instance for `ℤ[X]`.

Over a field, a polynomial is its leading coefficient times a monic polynomial with the
same roots in any domain it maps to (`Polynomial.exists_monic_eq_C_leadingCoeff_mul`).
-/

public section

namespace Polynomial

/-- A polynomial over a field is its leading coefficient times a monic polynomial with the same
roots in every domain `A` it maps to. -/
theorem exists_monic_eq_C_leadingCoeff_mul {R A : Type*} [Field R] [CommRing A] [IsDomain A]
    (f : R →+* A) (T : R[X]) :
    ∃ T' : R[X], T'.Monic ∧ T = C T.leadingCoeff * T' ∧ (T'.map f).roots = (T.map f).roots := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact ⟨1, monic_one, by simp, by simp⟩
  classical
  exact ⟨normalize T, monic_normalize hT, (leadingCoeff_mul_normalize T).symm,
    (associated_map_map f (normalize_associated T)).roots_eq⟩

/-- Associated integer polynomials with positive leading coefficients are equal. -/
theorem _root_.Associated.eq_of_leadingCoeff_pos {p q : ℤ[X]} (h : Associated p q)
    (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff) : p = q := by
  have hnorm (f : ℤ[X]) (hf : 0 < f.leadingCoeff) : normalize f = f := by
    simp [normalize_apply, Int.normUnit_eq, hf.le]
  exact h.eq_of_normalized (hnorm p hp) (hnorm q hq)

variable {R : Type*} [CommRing R] [NoZeroDivisors R] [NormalizationMonoid R]

/-- Normalizing a polynomial preserves its degree. This generalizes Mathlib's
`Polynomial.degree_normalize` from fields to any commutative ring without zero divisors carrying
a `NormalizationMonoid`. -/
@[simp]
theorem degree_normalize' (p : R[X]) : (normalize p).degree = p.degree := by
  rw [normalize_apply, coe_normUnit]
  exact degree_mul_C_of_isUnit (Units.isUnit _) p

/-- Normalizing a polynomial preserves its natural degree. This generalizes Mathlib's
`Polynomial.natDegree_normalize` from fields to any commutative ring without zero divisors
carrying a `NormalizationMonoid`. -/
@[simp]
theorem natDegree_normalize' (p : R[X]) :
    (normalize p).natDegree = p.natDegree :=
  natDegree_eq_of_degree_eq (degree_normalize' p)

/-- Normalizing a polynomial preserves its roots in any `R`-algebra. -/
@[simp]
theorem aeval_normalize_eq_zero_iff {S : Type*} [Semiring S] [Algebra R S] (x : S) (p : R[X]) :
    aeval x (normalize p) = 0 ↔ aeval x p = 0 := by
  rw [normalize_apply, map_mul]
  exact ((Units.isUnit (normUnit p)).map (aeval x)).mul_left_eq_zero

end Polynomial
