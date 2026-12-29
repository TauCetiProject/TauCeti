/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.MvPolynomial.Division

/-!
# Squarefree binary forms under field extension

Dehomogenizing a squarefree binary form preserves squarefreeness. Over a perfect field the
resulting polynomial is separable, so its roots stay simple in every extension. The only linear
factor invisible in this chart is the second variable, whose multiplicity can be read off
directly from the support. This supplies the simplicity hypothesis of
`MvPolynomial.IsHomogeneous.exists_linear_factors` over a splitting field.
-/

public section

namespace MvPolynomial

/-- Setting the second variable of a squarefree binary form to one gives a squarefree
univariate polynomial. -/
theorem IsHomogeneous.squarefree_aeval_X_one {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {F : MvPolynomial (Fin 2) R} {n : ℕ} (hF : F.IsHomogeneous n) (hsq : Squarefree F) :
    Squarefree (MvPolynomial.aeval ![Polynomial.X, 1] F : Polynomial R) := by
  set p : Polynomial R := MvPolynomial.aeval ![Polynomial.X, 1] F
  have hdeg : p.natDegree ≤ n := hF.natDegree_aeval_X_one_le
  have hd : p.homogenize p.natDegree ∣ F := by
    rw [← Polynomial.homogenize_eq_of_isHomogeneous hF rfl,
      Polynomial.homogenize_eq_X_pow_mul_homogenize_natDegree hdeg]
    exact dvd_mul_left _ _
  intro q hq
  have hm := (Polynomial.homogenize_dvd hq).trans hd
  have he : (q * q).natDegree = q.natDegree + q.natDegree := by
    rw [← sq, Polynomial.natDegree_pow, two_mul]
  rw [he, Polynomial.homogenize_mul _ _ le_rfl le_rfl] at hm
  simpa using (hsq _ hm).map (MvPolynomial.aeval ![(Polynomial.X : Polynomial R), 1])

/-- A squarefree binary form over a perfect field has no repeated linear factor after
extending the coefficient field, including the possible factor at infinity. -/
theorem IsHomogeneous.not_sq_dvd_map_of_squarefree {R K : Type*} [Field R] [PerfectField R]
    [Field K] {F : MvPolynomial (Fin 2) R} {n : ℕ} (hF : F.IsHomogeneous n)
    (hsq : Squarefree F) (f : R →+* K) (a b : K) :
    ¬(C a * X 0 + C b * X 1) ^ 2 ∣ F.map f := by
  intro hd
  by_cases ha : a = 0
  · have hx : X 1 ^ 2 ∣ F.map f := by
      simp only [ha, map_zero, zero_mul, zero_add, mul_pow] at hd
      exact dvd_of_mul_left_dvd hd
    rw [X_pow_dvd_iff, support_map_of_injective F f.injective] at hx
    have hu := hsq (X 1) (by rw [← sq, X_pow_dvd_iff]; exact hx)
    simpa using hu.map (eval fun _ ↦ (0 : R))
  have hs := PerfectField.separable_iff_squarefree.mpr (hF.squarefree_aeval_X_one hsq)
  have hp := map_dvd (MvPolynomial.aeval ![(Polynomial.X : Polynomial K), 1]) hd
  simp only [aeval_X_one_map, map_add, map_mul, aeval_C, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Polynomial.algebraMap_eq, sq] at hp
  have hu := Polynomial.natDegree_eq_zero_of_isUnit (hs.map.squarefree _ hp)
  rw [Polynomial.natDegree_linear ha] at hu
  exact one_ne_zero hu

end MvPolynomial
