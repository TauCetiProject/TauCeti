/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.FinTwo
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
public import TauCeti.RingTheory.MvPolynomial.BinaryMonomial
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.RingTheory.MvPolynomial.PolynomialOperator

/-!
# The polynomial model of symmetric powers in two variables

This file relates the symmetric-power representation `TauCeti.symPowerRep` of `GL₂` on
`Symᵏ(E²)` to dehomogenized binary forms, using the polynomial model
`TauCeti.symFinTwoToPolynomial` and `TauCeti.binaryFormToPolynomial` from the earlier
linear-algebra and MvPolynomial modules.

## Main results

* `TauCeti.symPowerRepEquivPolynomialRep_symFinTwoBasis`: the symmetric-power basis vector is
  sent to the binary monomial by the polynomial model.
* `TauCeti.symFinTwoToPolynomial_eq_binaryFormToPolynomial_symPowerRepEquivPolynomialRep`:
  `symFinTwoToPolynomial` is the dehomogenization of the binary-form model.
* `TauCeti.symFinTwoToPolynomial_symPowerRep_upperRightHom`: the polynomial model intertwines the
  upper unipotent action with translation.
-/

public section

open TauCeti Matrix Polynomial
open scoped TensorProduct

namespace TauCeti

section CommSemiring

variable {E : Type*} [CommSemiring E]

/-- The symmetric-power basis vector is sent to the binary monomial by the polynomial model. -/
theorem symPowerRepEquivPolynomialRep_symFinTwoBasis (k : ℕ) (m : Fin (k + 1)) :
    symPowerRepEquivPolynomialRep E 2 k (symFinTwoBasis E k m) =
      ⟨polynomialMonomial E k m, polynomialMonomial_mem_homogeneousSubmodule E k m⟩ := by
  apply Subtype.ext
  rw [symFinTwoBasis_apply, symFinTwoMonomial_eq_tprod]
  exact coe_symPowerRepEquivPolynomialRep_tprod_ite (Nat.lt_succ_iff.mp m.isLt)

/-- `symFinTwoToPolynomial` is the dehomogenization of the binary-form model of a symmetric
power. -/
theorem symFinTwoToPolynomial_eq_binaryFormToPolynomial_symPowerRepEquivPolynomialRep (k : ℕ)
    (v : Sym[E]^k(Fin 2 → E)) :
    symFinTwoToPolynomial (E := E) k v =
      binaryFormToPolynomial (E := E) k (symPowerRepEquivPolynomialRep E 2 k v) := by
  have h : symFinTwoToPolynomial (E := E) k =
      (binaryFormToPolynomial (E := E) k).comp
        (symPowerRepEquivPolynomialRep E 2 k).toLinearMap := by
    refine (symFinTwoBasis E k).ext fun m => ?_
    have h1 : symFinTwoToPolynomial (E := E) k (symFinTwoBasis E k m) = Polynomial.X ^ (m : ℕ) := by
      rw [symFinTwoBasis_apply, symFinTwoToPolynomial_symFinTwoMonomial]
    have h2 : binaryFormToPolynomial (E := E) k
        (symPowerRepEquivPolynomialRep E 2 k (symFinTwoBasis E k m)) =
          Polynomial.X ^ (m : ℕ) := by
      rw [symPowerRepEquivPolynomialRep_symFinTwoBasis,
        binaryFormToPolynomial_polynomialMonomial (k := k) (i := (m : ℕ))
          (hi := Nat.lt_succ_iff.mp m.isLt)]
    simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap]
    rw [h1, h2]
  exact LinearMap.congr_fun h v

end CommSemiring

section CommRing

variable {E : Type*} [CommRing E]

/-- The polynomial model of the symmetric power intertwines the upper unipotent action with
translation on a monomial basis vector. -/
private theorem symFinTwoToPolynomial_symPowerRep_upperRightHom_basis
    (k : ℕ) (t : E) (m : Fin (k + 1)) :
    symFinTwoToPolynomial (E := E) k (symPowerRep E 2 k
        (Matrix.GeneralLinearGroup.upperRightHom t) (symFinTwoBasis E k m)) =
      Polynomial.taylor t (Polynomial.X ^ (m : ℕ)) := by
  rw [symFinTwoToPolynomial_eq_binaryFormToPolynomial_symPowerRepEquivPolynomialRep]
  rw [binaryFormToPolynomial_apply, coe_symPowerRepEquivPolynomialRep_symPowerRep]
  rw [symPowerRepEquivPolynomialRep_symFinTwoBasis]
  rw [show (Matrix.GeneralLinearGroup.upperRightHom t : Matrix (Fin 2) (Fin 2) E) =
      Matrix.transvection (0 : Fin 2) 1 t by
        rw [upperRightHom_eq_transvectionUnit (R := E) t, coe_transvectionUnit]]
  dsimp only
  rw [polynomialMonomial_of_le (Nat.lt_succ_iff.mp m.isLt)]
  simp only [map_mul, map_pow]
  rw [polynomialAction_transvection_X (a := (0 : Fin 2)) (b := (1 : Fin 2)) t 0,
    polynomialAction_transvection_X (a := (0 : Fin 2)) (b := (1 : Fin 2)) t 1]
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true, add_zero]
  simp only [Polynomial.taylor_X_pow]
  simp [MvPolynomial.aeval_X]

/-- The polynomial model intertwines the upper unipotent action on every vector with translation. -/
theorem symFinTwoToPolynomial_symPowerRep_upperRightHom (k : ℕ) (t : E)
    (v : Sym[E]^k(Fin 2 → E)) :
    symFinTwoToPolynomial (E := E) k (symPowerRep E 2 k
        (Matrix.GeneralLinearGroup.upperRightHom t) v) =
      Polynomial.taylor t (symFinTwoToPolynomial (E := E) k v) := by
  have h : (symFinTwoToPolynomial (E := E) k).comp
        (symPowerRep E 2 k (Matrix.GeneralLinearGroup.upperRightHom t)) =
      (Polynomial.taylor t).comp (symFinTwoToPolynomial (E := E) k) := by
    refine (symFinTwoBasis E k).ext fun m => ?_
    have h1 : symFinTwoToPolynomial (E := E) k (symFinTwoBasis E k m) = Polynomial.X ^ (m : ℕ) := by
      rw [symFinTwoBasis_apply, symFinTwoToPolynomial_symFinTwoMonomial]
    simp only [LinearMap.comp_apply]
    rw [h1]
    exact symFinTwoToPolynomial_symPowerRep_upperRightHom_basis k t m
  exact LinearMap.congr_fun h v

end CommRing

end TauCeti
