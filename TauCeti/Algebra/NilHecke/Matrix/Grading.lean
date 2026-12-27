/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Endomorphisms
public import TauCeti.Algebra.NilHecke.Polynomial.Grading

/-!
# Degrees in the Artin matrix model of the nilHecke algebra

The Artin monomial indexed by `i` has degree `∑ r, 2 * i r`. A nilHecke element of
degree `d` therefore has matrix entry `(i,j)` homogeneous of degree
`d + degree j - degree i` in the symmetric polynomials. Conversely, these conditions on
all matrix entries characterize the degree of the nilHecke element.

Homogeneous projection is computed entrywise with these shifts. Thus the existing matrix
isomorphism preserves and reflects the grading, including over rings with zero divisors.
This is the matrix grading needed when passing to homogeneous cyclotomic coefficient ideals.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the graded nilHecke polynomial and matrix models.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Homogeneous projection in the nilHecke algebra becomes entrywise homogeneous
projection in the Artin matrix model, with the row and column degree shifts. -/
theorem matrixAlgEquiv_proj_apply (a : NilHeckeAlgebra R n) (d : ℤ)
    (i j : ArtinExponent n) :
    (matrixAlgEquiv R n (GradedAlgebra.proj (gradedPiece R n) d a) i j :
        MvPolynomial (Fin n) R) =
      weightedHomogeneousComponent (fun _ ↦ (2 : ℤ))
        (d + (∑ r : Fin n, (j r : ℕ) • (2 : ℤ)) -
          ∑ r : Fin n, (i r : ℕ) • (2 : ℤ)) (matrixAlgEquiv R n a i j) := by
  simp only [matrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rw [polynomialRepresentation_proj_apply (artinMonomialBasis_isWeightedHomogeneous R n j 2)]
  exact artinMonomialBasis_repr_weightedHomogeneousComponent R n 2 _ _ i

/-- A homogeneous nilHecke operator has homogeneous matrix entries in the degrees
prescribed by the Artin monomials in its column and row. -/
theorem matrixAlgEquiv_apply_isWeightedHomogeneous {a : NilHeckeAlgebra R n} {d : ℤ}
    (ha : a ∈ gradedPiece R n d) (i j : ArtinExponent n) :
    (matrixAlgEquiv R n a i j : MvPolynomial (Fin n) R).IsWeightedHomogeneous
      (fun _ ↦ (2 : ℤ)) (d + (∑ r : Fin n, (j r : ℕ) • (2 : ℤ)) -
          ∑ r : Fin n, (i r : ℕ) • (2 : ℤ)) := by
  rw [matrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  exact artinMonomialBasis_repr_isWeightedHomogeneous R n
    (polynomialRepresentation_isWeightedHomogeneous ha
      (artinMonomialBasis_isWeightedHomogeneous R n j 2)) i

/-- Entry degrees completely characterize the nilHecke grading in its matrix model. -/
theorem mem_gradedPiece_iff_matrixAlgEquiv {a : NilHeckeAlgebra R n} {d : ℤ} :
    a ∈ gradedPiece R n d ↔ ∀ i j : ArtinExponent n,
      (matrixAlgEquiv R n a i j : MvPolynomial (Fin n) R).IsWeightedHomogeneous
        (fun _ ↦ (2 : ℤ)) (d + (∑ r : Fin n, (j r : ℕ) • (2 : ℤ)) -
          ∑ r : Fin n, (i r : ℕ) • (2 : ℤ)) := by
  refine ⟨fun ha ↦ matrixAlgEquiv_apply_isWeightedHomogeneous ha, fun ha ↦ ?_⟩
  have h : GradedAlgebra.proj (gradedPiece R n) d a = a := by
    apply (matrixAlgEquiv R n).injective
    apply Matrix.ext
    intro i j
    apply Subtype.val_injective
    rw [matrixAlgEquiv_proj_apply, (ha i j).weightedHomogeneousComponent_same]
  rw [← h, GradedAlgebra.proj_apply]
  exact SetLike.coe_mem _

/-- A matrix unit with a homogeneous symmetric entry has the degree of that entry, shifted
by the degree of its row monomial minus the degree of its column monomial. -/
theorem matrixAlgEquiv_symm_single_mem_gradedPiece [DecidableEq (ArtinExponent n)]
    (i j : ArtinExponent n) {p : symmetricSubalgebra (Fin n) R} {d : ℤ}
    (hp : (p : MvPolynomial (Fin n) R).IsWeightedHomogeneous (fun _ ↦ (2 : ℤ)) d) :
    (matrixAlgEquiv R n).symm (Matrix.single i j p) ∈ gradedPiece R n
      (d + (∑ r : Fin n, (i r : ℕ) • (2 : ℤ)) -
        ∑ r : Fin n, (j r : ℕ) • (2 : ℤ)) := by
  rw [mem_gradedPiece_iff_matrixAlgEquiv, AlgEquiv.apply_symm_apply]
  intro a b
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simpa only [Matrix.single_apply_same, sub_add_cancel, add_sub_cancel_right] using hp
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
    simp [isWeightedHomogeneous_zero]

end TauCeti.NilHeckeAlgebra
