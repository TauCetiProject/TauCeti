/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Specialization

/-!
# The `T`-family of rank-two coefficient systems

The *`T`-family* is the coefficient system `tFamilySpecialization : R[e₁, e₂] → R[T]`, `e₁ ↦ 0`,
`e₂ ↦ -T`, the coefficient specialization
(`TauCeti.CircleAlgebra.coefficientSpecialization`) along the circle polynomial `x² - T`.
Evaluating it at `T = t` gives the coefficient system of `x² - t`. At `T = 0` this is the
coefficient system `e₁, e₂ ↦ 0` of Khovanov homology, with polynomial `x²`, and at `T = 1` it is
that of Lee's deformation `x² - 1`.

## Main definitions

* `TauCeti.CircleAlgebra.tFamilySpecialization`: the coefficient system `e₁ ↦ 0`, `e₂ ↦ -T`.

## Main statements

* `TauCeti.CircleAlgebra.map_singleLabelPolynomial_tFamilySpecialization`: its circle polynomial
  is `x² - T`.
* `TauCeti.CircleAlgebra.aeval_comp_tFamilySpecialization`: at `T = t` it is the coefficient system
  of `x² - t`.
* `TauCeti.CircleAlgebra.aeval_zero_comp_tFamilySpecialization`: at `T = 0` it is the
  specialization `e₁, e₂ ↦ 0`.

## References

* E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), 554-586, for the
  deformation `x² - 1`.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.CircleAlgebra

variable (R : Type*) [CommRing R]

/-- The **`T`-family** of rank-two coefficient systems: the specialization `R[e₁, e₂] → R[T]`
along `x² - T`, that is `e₁ ↦ 0` and `e₂ ↦ -T`. Its value at `T = 0` is the coefficient system
`x²` of Khovanov homology and its value at `T = 1` is Lee's deformation `x² - 1`. -/
def tFamilySpecialization : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  coefficientSpecialization R 2 (Polynomial.X ^ 2 - Polynomial.C Polynomial.X)

theorem tFamilySpecialization_def :
    tFamilySpecialization R =
      coefficientSpecialization R 2 (Polynomial.X ^ 2 - Polynomial.C Polynomial.X) := (rfl)

/-- The `T`-family sends `e₁` to `0`. -/
@[simp] theorem tFamilySpecialization_X_zero : tFamilySpecialization R (X 0) = 0 := by
  simp [tFamilySpecialization, Polynomial.coeff_X_pow]

/-- The `T`-family sends `e₂` to `-T`. -/
@[simp] theorem tFamilySpecialization_X_one :
    tFamilySpecialization R (X 1) = -Polynomial.X := by
  simp [tFamilySpecialization, Polynomial.coeff_X_pow]

/-- The circle polynomial of the `T`-family is `x² - T`. -/
theorem map_singleLabelPolynomial_tFamilySpecialization :
    (singleLabelPolynomial R 2).map
        (tFamilySpecialization R : MvPolynomial (Fin 2) R →+* Polynomial R) =
      Polynomial.X ^ 2 - Polynomial.C Polynomial.X := by
  simp [singleLabelPolynomial_two, sub_eq_add_neg]

/-- Evaluating the `T`-family at `T = t` gives the coefficient system `x² - t`. -/
theorem aeval_comp_tFamilySpecialization {S : Type*} [CommRing S] [Algebra R S] (t : S) :
    (Polynomial.aeval t).comp (tFamilySpecialization R) =
      coefficientSpecialization R 2 (Polynomial.X ^ 2 - Polynomial.C t) := by
  rw [tFamilySpecialization, ← coefficientSpecialization_map]
  simp

/-- At `T = 0` the `T`-family is the specialization `e₁, e₂ ↦ 0` of Khovanov homology. -/
theorem aeval_zero_comp_tFamilySpecialization {S : Type*} [CommRing S] [Algebra R S] :
    (Polynomial.aeval (0 : S)).comp (tFamilySpecialization R) = aeval 0 := by
  ext i
  fin_cases i <;> simp

end TauCeti.CircleAlgebra
