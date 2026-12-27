/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Cyclotomic.Matrix
public import TauCeti.Algebra.NilHecke.Vanishing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.VariablePower
public import TauCeti.Combinatorics.Young.Rect.Partitions
public import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# The Grassmannian matrix model of the cyclotomic nilHecke algebra

Over any commutative ring `R`, the level `ℓ` cyclotomic nilHecke algebra on `n ≤ ℓ`
strands is the algebra of matrices of size `n!` over
`Λₙ / (h_(ℓ-n+1), …, h_ℓ)`. The coefficient ideal in the Artin matrix model is exactly
this Grassmannian ideal. Transporting matrix units decorated with rectangular Schur
classes gives a basis over `R`.

Consequently the cyclotomic nilHecke algebra is finite free over every commutative ring.
For nonzero `R` its rank is `(n!)² * choose ℓ n`, including zero strands and the vanishing
case `ℓ < n`. Under the single-colour quiver Hecke equivalence this computes the
single-colour cyclotomic blocks.

## References

* A. D. Lauda, *An introduction to diagrammatic algebra and categorified quantum sl₂*,
  §5.4, for cyclotomic nilHecke algebras and Grassmannian cohomology.

The construction combines `CyclotomicNilHeckeAlgebra.matrixAlgEquiv`, the variable-power
coefficient calculation, and `grassmannianSchurBasis`.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial

variable (R : Type*) [CommRing R] (n ℓ : ℕ)

/-- The cyclotomic matrix relations are the complete-symmetric-function relations of the
Grassmannian of `n`-planes in `ℓ` dimensions. There are no relations on zero strands. -/
theorem NilHeckeAlgebra.cyclotomicCoefficientIdeal_eq_grassmannianIdeal (h : n ≤ ℓ) :
    NilHeckeAlgebra.cyclotomicCoefficientIdeal R n ℓ = grassmannianIdeal n (ℓ - n) R := by
  cases n with
  | zero =>
    rw [NilHeckeAlgebra.cyclotomicCoefficientIdeal_eq_span, grassmannianIdeal_eq_span]
    simp
  | succ n =>
    rw [NilHeckeAlgebra.cyclotomicCoefficientIdeal_eq_span_repr (0 : Fin (n + 1))]
    conv_lhs => rw [← Nat.add_sub_of_le h]
    exact span_artinMonomialBasis_repr_X_zero_pow_eq_grassmannianIdeal (ℓ - (n + 1))

namespace CyclotomicNilHeckeAlgebra

/-- The cyclotomic nilHecke algebra is a matrix algebra over the Grassmannian quotient of
symmetric polynomials, with rows and columns indexed by Artin exponents. -/
def grassmannianMatrixAlgEquiv (h : n ≤ ℓ) :
    CyclotomicNilHeckeAlgebra R n ℓ ≃ₐ[R]
      Matrix (ArtinExponent n) (ArtinExponent n)
        (symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n (ℓ - n) R) :=
  (matrixAlgEquiv R n ℓ).trans
    (Ideal.quotientEquivAlgOfEq R
      (NilHeckeAlgebra.cyclotomicCoefficientIdeal_eq_grassmannianIdeal R n ℓ h)).mapMatrix

/-- The Grassmannian model reduces the Artin matrix entrywise modulo the complete
symmetric relations. -/
@[simp]
theorem grassmannianMatrixAlgEquiv_mkAlgHom_apply (h : n ≤ ℓ)
    (a : NilHeckeAlgebra R n) (i j : ArtinExponent n) :
    grassmannianMatrixAlgEquiv R n ℓ h (mkAlgHom a) i j =
      Ideal.Quotient.mk (grassmannianIdeal n (ℓ - n) R)
        (NilHeckeAlgebra.matrixAlgEquiv R n a i j) := by
  simp [grassmannianMatrixAlgEquiv, matrixAlgEquiv_mkAlgHom, matrixReduction_apply]

/-- A basis of the cyclotomic nilHecke algebra indexed by a pair of Artin exponents and a
Young diagram in the `n × (ℓ - n)` rectangle. Its matrix image is a matrix unit decorated
with the corresponding Schur class. -/
def grassmannianBasis (h : n ≤ ℓ) :
    Module.Basis (ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (ℓ - n))) R
      (CyclotomicNilHeckeAlgebra R n ℓ) :=
  ((grassmannianSchurBasis n (ℓ - n) R).matrix (ArtinExponent n) (ArtinExponent n)).map
    (grassmannianMatrixAlgEquiv R n ℓ h).symm.toLinearEquiv

/-- The characteristic matrix-unit formula for the rectangular Schur basis. -/
@[simp]
theorem grassmannianMatrixAlgEquiv_grassmannianBasis (h : n ≤ ℓ)
    (i j : ArtinExponent n) (μ : Set.Iic (YoungDiagram.rect n (ℓ - n))) :
    grassmannianMatrixAlgEquiv R n ℓ h (grassmannianBasis R n ℓ h (i, j, μ)) =
      Matrix.single i j (Ideal.Quotient.mk (grassmannianIdeal n (ℓ - n) R)
        (symmetricDiagramSchurPoly n R μ)) := by
  simp [grassmannianBasis]

/-- A Grassmannian basis vector is the class of the nilHecke element whose Artin matrix is a
matrix unit decorated with the corresponding Schur polynomial. -/
theorem grassmannianBasis_eq_mkAlgHom (h : n ≤ ℓ)
    (i j : ArtinExponent n) (μ : Set.Iic (YoungDiagram.rect n (ℓ - n))) :
    grassmannianBasis R n ℓ h (i, j, μ) =
      mkAlgHom ((NilHeckeAlgebra.matrixAlgEquiv R n).symm
        (Matrix.single i j (symmetricDiagramSchurPoly n R μ))) := by
  apply (grassmannianMatrixAlgEquiv R n ℓ h).injective
  rw [grassmannianMatrixAlgEquiv_grassmannianBasis]
  ext a b
  rw [grassmannianMatrixAlgEquiv_mkAlgHom_apply, AlgEquiv.apply_symm_apply]
  exact (congrFun₂ (Matrix.map_single i j _ (Ideal.Quotient.mk _)) a b).symm

/-- Cyclotomic nilHecke algebras are free over every commutative coefficient ring,
including when the number of strands exceeds the level and the algebra is zero. -/
instance moduleFree : Module.Free R (CyclotomicNilHeckeAlgebra R n ℓ) := by
  by_cases h : n ≤ ℓ
  · exact Module.Free.of_basis (grassmannianBasis R n ℓ h)
  · let := subsingleton_of_lt (R := R) (by omega : ℓ < n)
    infer_instance

/-- The rank of a cyclotomic nilHecke algebra over a nonzero commutative ring is independent
of the coefficient ring. For `ℓ < n` both sides vanish. -/
theorem finrank [Nontrivial R] :
    Module.finrank R (CyclotomicNilHeckeAlgebra R n ℓ) = n.factorial ^ 2 * ℓ.choose n := by
  by_cases h : n ≤ ℓ
  · rw [Module.finrank_eq_card_basis (grassmannianBasis R n ℓ h)]
    rw [Fintype.card_prod, Fintype.card_prod, card_artinExponent,
      ← Nat.card_eq_fintype_card, YoungDiagram.natCard_le_rect, Nat.add_sub_of_le h]
    simp only [pow_two, mul_assoc]
  · let := subsingleton_of_lt (R := R) (by omega : ℓ < n)
    rw [Module.finrank_eq_zero_of_subsingleton, Nat.choose_eq_zero_of_lt (by omega : ℓ < n),
      mul_zero]

/-- Over a nonzero coefficient ring the cyclotomic nilHecke algebra vanishes exactly
when the number of strands exceeds the level. -/
theorem subsingleton_iff [Nontrivial R] :
    Subsingleton (CyclotomicNilHeckeAlgebra R n ℓ) ↔ ℓ < n := by
  constructor
  · intro h
    let := h
    have hz := Module.finrank_zero_of_subsingleton
      (R := R) (M := CyclotomicNilHeckeAlgebra R n ℓ)
    rw [finrank] at hz
    exact Nat.choose_eq_zero_iff.mp
      ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (Nat.factorial_ne_zero n)))
  · exact subsingleton_of_lt

end CyclotomicNilHeckeAlgebra

end TauCeti
