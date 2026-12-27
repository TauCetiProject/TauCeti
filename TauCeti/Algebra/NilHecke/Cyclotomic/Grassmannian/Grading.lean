/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Cyclotomic.Grading
public import TauCeti.Algebra.NilHecke.Cyclotomic.Grassmannian.Basic
import TauCeti.Algebra.Module.GradedModule.Basis
import TauCeti.Algebra.NilHecke.Matrix.Grading

/-!
# Degrees in the Grassmannian basis of a cyclotomic nilHecke algebra

For `n ≤ ℓ`, the level `ℓ` cyclotomic nilHecke algebra on `n` strands has a basis of matrix
units decorated by Schur classes. The vector with row exponent `a`, column exponent `b` and
Young diagram `μ` is homogeneous of degree `2 (|μ| + |a| - |b|)`. The vectors of each degree
therefore form a basis of that homogeneous piece, and over a nonzero commutative ring its rank
is the number of such vectors, independently of the ring.

## References

* A. D. Lauda, *An introduction to diagrammatic algebra and categorified quantum sl₂*,
  §5.4, for the cyclotomic nilHecke Grassmannian model.
-/

public section

noncomputable section

namespace TauCeti.CyclotomicNilHeckeAlgebra

open MvPolynomial

/-- The degree of the Schur-decorated matrix unit with row exponent `x.1`, column exponent
`x.2.1` and Young diagram `x.2.2`. -/
def grassmannianBasisDegree (n ℓ : ℕ)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (ℓ - n))) : ℤ :=
  x.2.2.val.card • (2 : ℤ) +
    (∑ r : Fin n, (x.1 r : ℕ) • (2 : ℤ)) - ∑ r : Fin n, (x.2.1 r : ℕ) • (2 : ℤ)

/-- The degree adds the Schur degree to the row degree and subtracts the column degree. -/
theorem grassmannianBasisDegree_def (n ℓ : ℕ)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (ℓ - n))) :
    grassmannianBasisDegree n ℓ x =
      x.2.2.val.card • (2 : ℤ) +
        (∑ r : Fin n, (x.1 r : ℕ) • (2 : ℤ)) - ∑ r : Fin n, (x.2.1 r : ℕ) • (2 : ℤ) := (rfl)

variable (R : Type*) [CommRing R] (n ℓ : ℕ)

/-- Every Schur-decorated matrix unit is homogeneous of its expected degree. -/
theorem grassmannianBasis_mem_gradedPiece (h : n ≤ ℓ)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (ℓ - n))) :
    grassmannianBasis R n ℓ h x ∈ gradedPiece R n ℓ (grassmannianBasisDegree n ℓ x) := by
  rcases x with ⟨a, b, μ⟩
  rw [grassmannianBasis_eq_mkAlgHom, grassmannianBasisDegree_def]
  apply mkAlgHom_mem_gradedPiece
  apply NilHeckeAlgebra.matrixAlgEquiv_symm_single_mem_gradedPiece
  rw [coe_symmetricDiagramSchurPoly]
  exact isHomogeneous_diagramSchurPoly.isWeightedHomogeneous_const 2

/-- In each degree, the Schur-decorated matrix units of that degree form a basis. -/
def grassmannianDegreeBasis (h : n ≤ ℓ) (d : ℤ) :
    Module.Basis
      {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (ℓ - n)) //
        grassmannianBasisDegree n ℓ x = d} R (gradedPiece R n ℓ d) :=
  Module.Basis.decompositionPiece (grassmannianBasis R n ℓ h) _ _
    (grassmannianBasis_mem_gradedPiece R n ℓ h) d

/-- A vector of the degree basis is the corresponding vector of the Grassmannian basis. -/
@[simp]
theorem coe_grassmannianDegreeBasis_apply (h : n ≤ ℓ) (d : ℤ)
    (x : {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (ℓ - n)) //
      grassmannianBasisDegree n ℓ x = d}) :
    (grassmannianDegreeBasis R n ℓ h d x : CyclotomicNilHeckeAlgebra R n ℓ) =
      grassmannianBasis R n ℓ h x.val :=
  Module.Basis.coe_decompositionPiece_apply _ _ _ _ _ _

/-- The rank in degree `d` counts the Schur-decorated matrix units of that degree. -/
theorem finrank_gradedPiece [Nontrivial R] (h : n ≤ ℓ) (d : ℤ) :
    Module.finrank R (gradedPiece R n ℓ d) =
      Nat.card
        {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (ℓ - n)) //
          grassmannianBasisDegree n ℓ x = d} :=
  Module.finrank_eq_nat_card_basis (grassmannianDegreeBasis R n ℓ h d)

end TauCeti.CyclotomicNilHeckeAlgebra
