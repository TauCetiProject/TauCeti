/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.QuantumGroups.QuantumPlane.Grading

import Mathlib.Algebra.BigOperators.Finsupp.Fin
import Mathlib.Algebra.MvPolynomial.Coeff
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The quantum plane with parameter one

Over a commutative semiring `R`, the quantum plane `R⟨x, y⟩ / (x y - q y x)` with `q = 1` is the
polynomial ring `R[x, y]`, and its part of total degree `n` is the module of binary forms of
degree `n`. The parameter is a variable `q` with a proof of `q = 1`, so that the equivalence
applies to parameters that are not syntactically `1`.

## Main definitions

* `TauCeti.QuantumPlane.equivMvPolynomial`: the quantum plane with parameter `1` is `R[x, y]`.

## Main results

* `TauCeti.QuantumPlane.map_equivMvPolynomial_homogeneousSubmodule`: the degree-`n` part is the
  module of binary forms of degree `n`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter IV.
-/

public section

noncomputable section

open Module MvPolynomial

namespace TauCeti.QuantumPlane

variable {R : Type*} [CommSemiring R]

/-- The exponent vector of `y^j x^k`, with `x = X 0` and `y = X 1`. -/
private def exponentEquiv : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  (Equiv.prodComm ℕ ℕ).trans (finTwoArrowEquiv' ℕ).symm

private theorem exponentEquiv_apply (j k : ℕ) :
    exponentEquiv (j, k) = (finTwoArrowEquiv' ℕ).symm (k, j) := by
  simp [exponentEquiv]

private theorem degree_exponentEquiv (j k : ℕ) : (exponentEquiv (j, k)).degree = j + k := by
  simp [Finsupp.degree_eq_sum, exponentEquiv_apply, add_comm]

private theorem monomial_exponentEquiv (j k : ℕ) :
    monomial (exponentEquiv (j, k)) (1 : R) = X 1 ^ j * X 0 ^ k := by
  simpa [exponentEquiv_apply, mul_comm] using monomial_fin_two (exponentEquiv (j, k)) (1 : R)

/-- The quantum plane with parameter `1` is the polynomial ring in `x = X 0` and `y = X 1`. -/
def equivMvPolynomial {q : R} (hq : q = 1) : QuantumPlane q ≃ₐ[R] MvPolynomial (Fin 2) R :=
  have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) R) = q • (X 1 * X 0) := by
    rw [hq, one_smul, mul_comm]
  AlgEquiv.ofBijective (lift (X 0) (X 1) hxy) <| by
    have h : (lift (X 0) (X 1) hxy).toLinearMap =
        ((basis q).equiv (basisMonomials (Fin 2) R) exponentEquiv).toLinearMap :=
      (basis q).ext fun ⟨j, k⟩ => by
        have hl : lift (X 0) (X 1) hxy (basis q (j, k)) = X 1 ^ j * X 0 ^ k := by
          simp [QuantumPlane.basis_apply]
        simp [hl, monomial_exponentEquiv]
    rw [← AlgHom.coe_toLinearMap, h]
    exact LinearEquiv.bijective _

variable {q : R} (hq : q = 1)

@[simp]
theorem equivMvPolynomial_x : equivMvPolynomial hq (x q) = X 0 := by
  simp [equivMvPolynomial]

@[simp]
theorem equivMvPolynomial_y : equivMvPolynomial hq (y q) = X 1 := by
  simp [equivMvPolynomial]

@[simp]
theorem equivMvPolynomial_symm_X_zero : (equivMvPolynomial hq).symm (X 0) = x q := by
  rw [AlgEquiv.symm_apply_eq, equivMvPolynomial_x]

@[simp]
theorem equivMvPolynomial_symm_X_one : (equivMvPolynomial hq).symm (X 1) = y q := by
  rw [AlgEquiv.symm_apply_eq, equivMvPolynomial_y]

@[simp]
theorem equivMvPolynomial_basis (j k : ℕ) :
    equivMvPolynomial hq (basis q (j, k)) = X 1 ^ j * X 0 ^ k := by
  simp [QuantumPlane.basis_apply]

/-- With parameter `1`, the degree-`n` part of the quantum plane is the module of binary forms of
degree `n`. -/
theorem map_equivMvPolynomial_homogeneousSubmodule (n : ℕ) :
    (homogeneousSubmodule q n).map (equivMvPolynomial hq).toLinearMap =
      MvPolynomial.homogeneousSubmodule (Fin 2) R n := by
  apply le_antisymm
  · rw [homogeneousSubmodule_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨j, k⟩, rfl, rfl⟩, rfl⟩
    simpa using (isHomogeneous_X_pow (R := R) (1 : Fin 2) j).mul (isHomogeneous_X_pow 0 k)
  · refine MvPolynomial.homogeneousSubmodule_le_iff.mpr fun d hdeg => ?_
    obtain ⟨⟨j, k⟩, rfl⟩ := exponentEquiv.surjective d
    have hjk : j + k = n := (degree_exponentEquiv j k).symm.trans hdeg
    rw [monomial_exponentEquiv]
    refine ⟨basis q (j, k), hjk ▸ basis_mem_homogeneousSubmodule q j k, ?_⟩
    simp

end TauCeti.QuantumPlane
