/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Conjugation
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Matrix coefficients of a closed immersion into a general linear group

A closed immersion of an affine group `G` into `GLₙ` gives a homomorphism of monoid schemes from
`G` to the matrices of size `n`. On coordinate rings this is the homomorphism of bialgebras
`TauCeti.GeneralLinear.ClosedImmersion.matrixCoord`. The matrix entries alone do not generate the
coordinate ring of `G` in general, because the inverse of the determinant is not a polynomial in
them. The entries of the matrix and of its inverse do.

## Main declarations

* `TauCeti.GeneralLinear.ClosedImmersion.matrixCoord`: the matrix coefficients of a closed
  immersion.
* `TauCeti.GeneralLinear.ClosedImmersion.pointMatrix_matrixCoord`: the matrix of a point.
* `TauCeti.GeneralLinear.ClosedImmersion.adjoin_range_matrixCoord_union_antipode`: the matrix
  coefficients and their images under the antipode generate the coordinate ring.
-/

public section

noncomputable section

open WithConv

namespace TauCeti.GeneralLinear.ClosedImmersion

variable {k H : Type*} [CommRing k]

section Bialgebra

variable [Semiring H] [Bialgebra k H] (e : ClosedImmersion k H)

/-- The matrix coefficients of a closed immersion into `GLₙ`: the composite `G → GLₙ → Mat_n` on
coordinate rings. -/
def matrixCoord : MatrixMonoid.coordinateBialgebra k (Fin e.dim) →ₐc[k] H :=
  e.coord.comp (polynomialCoordinateBialgHom k e.dim)

/-- The matrix coefficients are the coordinates of the closed immersion at the entries of the
generic matrix. -/
@[simp]
theorem matrixCoord_X (i j : Fin e.dim) :
    e.matrixCoord (MatrixMonoid.coordinateBialgebraAlgEquiv k (Fin e.dim) (.X (i, j))) =
      e.coord (genericMatrix k e.dim i j) := by
  rw [matrixCoord, BialgHom.comp_apply, polynomialCoordinateBialgHom_apply, genericMatrix_apply]

/-- The matrix by which a point acts is the matrix of the point under the closed immersion. -/
@[simp]
theorem pointMatrix_matrixCoord {R : Type*} [CommRing R] [Algebra k R]
    (g : WithConv (H →ₐ[k] R)) :
    e.matrixCoord.pointMatrix g = (e.onPoints R g : Matrix (Fin e.dim) (Fin e.dim) R) :=
  Matrix.ext fun i j ↦ by rw [BialgHom.pointMatrix_apply, matrixCoord_X, onPoints_apply]

end Bialgebra

/-- **The entries of the matrix and of its inverse generate the coordinate ring** of a closed
subgroup of `GLₙ`. -/
theorem adjoin_range_matrixCoord_union_antipode [Semiring H] [HopfAlgebra k H]
    (e : ClosedImmersion k H) :
    Algebra.adjoin k (Set.range e.matrixCoord ∪
      HopfAlgebra.antipode k (A := H) '' Set.range e.matrixCoord) = ⊤ := by
  have h := Algebra.adjoin_image_eq_range (e.coord : coordinateHopfAlgebra k e.dim →ₐ[k] H)
    (adjoin_coordinateHopfAlgebra_X_union_antipode_X k e.dim)
  rw [(AlgHom.range_eq_top _).mpr e.surjective] at h
  rw [eq_top_iff, ← h]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩, rfl⟩
  · exact .inl ⟨_, (e.matrixCoord_X i j).trans (by rw [genericMatrix_apply]; rfl)⟩
  · refine .inr ⟨_, ⟨_, e.matrixCoord_X i j⟩, ?_⟩
    rw [genericMatrix_apply]
    exact (BialgHomClass.map_antipode e.coord _).symm

end TauCeti.GeneralLinear.ClosedImmersion
