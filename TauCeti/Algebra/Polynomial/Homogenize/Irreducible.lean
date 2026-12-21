/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Degree.Units
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Irreducibility of binary homogenizations

Over a domain `R`, a polynomial `p ∈ R[X]` is irreducible exactly when the binary form
`p.homogenize p.natDegree = Y ^ deg p · p(X / Y)` is irreducible in `R[X, Y]`
(`Polynomial.irreducible_homogenize_natDegree_iff`).

Factorizations correspond under dehomogenization at `Y = 1`: the factors of a binary form are
binary forms, and a factor whose dehomogenization is a unit is itself a unit, because the value of
the form at `(1, 0)` is the leading coefficient of `p`, which is nonzero. Homogenizing in the
degree of `p` matters: in any larger degree the form is divisible by `Y`.

So each irreducible polynomial of degree `d` gives an irreducible binary form of degree `d`; this
is how binary forms over a finite field are counted by the degrees of their irreducible factors.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A factor `A` of a binary form `F` of degree `n` with `F(1, 0) ≠ 0` is a unit as soon as its
dehomogenization `A(X, 1)` is: otherwise `A` would have positive degree, and its dehomogenization
would have the nonzero leading coefficient `A(1, 0)`. -/
private theorem isUnit_of_isUnit_aeval_of_dvd {F A : MvPolynomial (Fin 2) R} {n : ℕ}
    (hF : F.IsHomogeneous n) (h10 : MvPolynomial.eval ![1, 0] F ≠ 0) (hA : A ∣ F)
    (hu : IsUnit (MvPolynomial.aeval ![(X : R[X]), 1] A)) : IsUnit A := by
  obtain ⟨B, rfl⟩ := hA
  have hB : B ≠ 0 := by
    rintro rfl
    simp at h10
  have hAh := hF.of_mul_left hB
  obtain ⟨r, hr, hrA⟩ := Polynomial.isUnit_iff.mp hu
  -- The value `A(1, 0)` is the coefficient of `X ^ deg A` in the dehomogenization `C r`.
  have hcoeff := hAh.coeff_aeval_X_one
  rw [← hrA, coeff_C] at hcoeff
  rcases eq_or_ne A.totalDegree 0 with h0 | h0
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0] at hrA ⊢
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, C_inj] at hrA
    exact (hrA ▸ hr).map MvPolynomial.C
  · simp only [h0, ↓reduceIte] at hcoeff
    rw [map_mul, ← hcoeff, zero_mul] at h10
    exact absurd rfl h10

/-- **Irreducibility of binary homogenizations.** Over a domain, the binary form
`p.homogenize p.natDegree` of degree `natDegree p` is irreducible in `R[X, Y]` exactly when `p`
is irreducible in `R[X]`. -/
theorem irreducible_homogenize_natDegree_iff {p : R[X]} :
    Irreducible (p.homogenize p.natDegree) ↔ Irreducible p := by
  set φ := MvPolynomial.aeval (R := R) ![(X : R[X]), 1]
  have hφ : φ (p.homogenize p.natDegree) = p := aeval_homogenize_X_one p le_rfl
  refine ⟨fun h ↦ ⟨fun hp ↦ h.not_isUnit ?_, fun a b hab ↦ ?_⟩,
    fun h ↦ ⟨fun hu ↦ h.not_isUnit (hφ ▸ hu.map φ), fun A B hAB ↦ ?_⟩⟩
  · -- A unit `p = C u` homogenizes to the unit `C u`.
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hp
    rw [natDegree_C, homogenize_C, pow_zero, mul_one]
    exact hr.map MvPolynomial.C
  · -- A factorization `p = a b` homogenizes to a factorization of the binary form.
    have ha : a ≠ 0 := by
      rintro rfl
      exact h.ne_zero (by rw [hab, zero_mul, homogenize_zero])
    have hb : b ≠ 0 := by
      rintro rfl
      exact h.ne_zero (by rw [hab, mul_zero, homogenize_zero])
    have hsplit : p.homogenize p.natDegree =
        a.homogenize a.natDegree * b.homogenize b.natDegree := by
      rw [hab, natDegree_mul ha hb, homogenize_mul _ _ le_rfl le_rfl]
    refine (h.isUnit_or_isUnit hsplit).imp (fun hu ↦ ?_) fun hu ↦ ?_
    · simpa [φ] using hu.map φ
    · simpa [φ] using hu.map φ
  · -- The dehomogenization of a factorization of the binary form factors `p`.
    have hF := isHomogeneous_homogenize (n := p.natDegree) p
    have h10 : MvPolynomial.eval ![1, 0] (p.homogenize p.natDegree) ≠ 0 := by
      rw [← hF.coeff_aeval_X_one, aeval_homogenize_X_one p le_rfl, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr h.ne_zero
    have hp : p = φ A * φ B := by rw [← map_mul, ← hAB, hφ]
    refine (h.isUnit_or_isUnit hp).imp (fun hu ↦ ?_) fun hu ↦ ?_
    · exact isUnit_of_isUnit_aeval_of_dvd hF h10 (hAB ▸ dvd_mul_right A B) hu
    · exact isUnit_of_isUnit_aeval_of_dvd hF h10 (hAB ▸ dvd_mul_left B A) hu

end Polynomial
