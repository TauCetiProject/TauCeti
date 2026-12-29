/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Homogeneous
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Matrix coordinates as a symmetric algebra

The ring of polynomials in the entries of a square matrix with rows and columns indexed by a finite
type `ι` is the symmetric algebra of the direct sum of copies of `ι → R` indexed by `ι`, one for
each row. This file states the identification for the coordinate bialgebra of the matrix monoid and
shows that it respects homogeneous degrees.

## Main declarations

* `TauCeti.MatrixMonoid.polynomialEquivSymmetricAlgebra`: the identification.
* `TauCeti.MatrixMonoid.polynomialEquivSymmetricAlgebra_mem_homogeneousSubmodule_iff`: it respects
  homogeneous degrees.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

namespace TauCeti.MatrixMonoid

universe u v

variable (R : Type u) [CommRing R] (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- Polynomials in the entries of a square matrix with rows and columns indexed by a finite type `ι`
are the symmetric algebra of the direct sum of copies of `ι → R` indexed by `ι`: the entry `(i, j)`
is the `j`-th basis vector of the `i`-th copy. -/
noncomputable def polynomialEquivSymmetricAlgebra :
    coordinateBialgebra R ι ≃ₐ[R] SymmetricAlgebra R (ι → ι → R) :=
  (coordinateBialgebraAlgEquiv R ι).symm.trans
    (SymmetricAlgebra.equivMvPolynomial ((Pi.basis fun _ : ι ↦ Pi.basisFun R ι).reindex
      (Equiv.sigmaEquivProd ι ι))).symm

/-- The matrix entry `(i, j)` corresponds to the `j`-th basis vector of the `i`-th copy of
`ι → R`. -/
@[simp]
theorem polynomialEquivSymmetricAlgebra_X (i j : ι) :
    polynomialEquivSymmetricAlgebra R ι
        (coordinateBialgebraAlgEquiv R ι (MvPolynomial.X (i, j))) =
      SymmetricAlgebra.ι R _ (Pi.single i (Pi.single j 1)) := by
  simp [polynomialEquivSymmetricAlgebra]

/-- The `j`-th basis vector of the `i`-th copy of `ι → R` corresponds to the matrix entry
`(i, j)`. -/
@[simp]
theorem polynomialEquivSymmetricAlgebra_symm_ι_single (i j : ι) :
    (polynomialEquivSymmetricAlgebra R ι).symm
        (SymmetricAlgebra.ι R _ (Pi.single i (Pi.single j 1))) =
      coordinateBialgebraAlgEquiv R ι (MvPolynomial.X (i, j)) :=
  (AlgEquiv.symm_apply_eq _).mpr (polynomialEquivSymmetricAlgebra_X R ι i j).symm

/-- The identification with the symmetric algebra preserves homogeneous degrees. -/
@[simp]
theorem polynomialEquivSymmetricAlgebra_mem_homogeneousSubmodule_iff {d : ℕ}
    {p : coordinateBialgebra R ι} :
    polynomialEquivSymmetricAlgebra R ι p ∈
        SymmetricAlgebra.homogeneousSubmodule R (ι → ι → R) d ↔
      p ∈ homogeneousSubcoalgebra R ι d := by
  obtain ⟨p, rfl⟩ := (coordinateBialgebraAlgEquiv R ι).surjective p
  rw [mem_homogeneousSubcoalgebra, polynomialEquivSymmetricAlgebra,
    AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    ← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff, AlgEquiv.apply_symm_apply]

end TauCeti.MatrixMonoid
