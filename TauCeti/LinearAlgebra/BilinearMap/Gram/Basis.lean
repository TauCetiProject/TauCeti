/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.BilinearMap.Gram.Congruence

/-!
# Bases detected by a matrix of pairings of unit determinant

Let `B : M →ₗ[R] N →ₗ[R] R` be a pairing over a commutative ring `R`, and let `v : ι → M` and
`w : ι → N` be finite families with the same index type. If the matrix of pairings
`G i j = B (v i) (w j)` has unit determinant and `M` is free of rank `card ι`, then `v` is a basis
of `M`. No hypothesis on `N` is needed. Over `ℤ` this is stronger than linear independence: for
the standard symplectic form on `ℤ²` with basis `a, b`, the family `2a, b` is linearly independent
of the right size but spans a sublattice of index two, and its matrix of pairings against itself
has determinant `4`.

The proof expands `v` in any basis `b` of `M` indexed by `ι`: the matrix of pairings of `v` with `w`
is `Pᵀ` times the matrix of pairings of `b` with `w`, where `P = b.toMatrix v`
(`LinearMap.basis_toMatrix_transpose_mul_toMatrix₂Aux`). Taking determinants,
`det G = b.det v * det (B (b i) (w j))`, so `b.det v` is a unit, and Mathlib's criterion
`Module.Basis.is_basis_iff_det` makes `v` a basis.

This is the integrality test for a marking of an integral lattice by explicit classes: `2m`
classes in the first homology of a closed oriented surface of genus `m` whose intersection matrix
is the standard symplectic matrix form an integral basis, not merely a rational one. A sublattice
of index `d` spanned by them would have intersection determinant divisible by `d²`.

## Main results

* `LinearMap.det_toMatrix₂Aux_eq_basis_det_mul`: the determinant form of the one-sided change of
  basis `LinearMap.basis_toMatrix_transpose_mul_toMatrix₂Aux`,
  `det (B (v i) (w j)) = b.det v * det (B (b i) (w j))`.
* `LinearMap.isUnit_basis_det_of_isUnit_det`: a unit determinant of pairings makes `b.det v` a
  unit.
* `LinearMap.basisOfIsUnitDet`: the basis of a free module of rank `card ι` given by a family
  whose matrix of pairings against some family has unit determinant, with
  `LinearMap.coe_basisOfIsUnitDet`.
* `LinearMap.BilinForm.toMatrix_basisOfIsUnitDet`: for a bilinear form, the Gram matrix of that
  basis is the given matrix of pairings; for instance a family with Gram matrix `Matrix.J` is a
  symplectic basis.
-/

public section

open Matrix Module

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommMonoid N]
  [Module R N] [Fintype ι] [DecidableEq ι] (B : M →ₗ[R] N →ₗ[R] R)

/-- **The determinant of a matrix of pairings factors through any basis.** For a basis `b` of `M`
indexed by `ι` and families `v` in `M` and `w` in `N` indexed by `ι`,
`det (B (v i) (w j)) = b.det v * det (B (b i) (w j))`. -/
theorem det_toMatrix₂Aux_eq_basis_det_mul (b : Basis ι R M) (v : ι → M) (w : ι → N) :
    (toMatrix₂Aux R v w B).det = b.det v * (toMatrix₂Aux R (b : ι → M) w B).det := by
  rw [← basis_toMatrix_transpose_mul_toMatrix₂Aux B b v w, det_mul, det_transpose,
    Basis.det_apply]

variable {B} {v : ι → M} {w : ι → N} {G : Matrix ι ι R}

/-- **A matrix of pairings of unit determinant makes the basis determinant a unit.** If the
pairings `B (v i) (w j)` form a matrix `G` of unit determinant, then `b.det v` is a unit for every
basis `b` of `M` indexed by `ι`. -/
theorem isUnit_basis_det_of_isUnit_det (hG : ∀ i j, B (v i) (w j) = G i j) (hdet : IsUnit G.det)
    (b : Basis ι R M) : IsUnit (b.det v) := by
  have hmat : toMatrix₂Aux R v w B = G := by
    ext i j
    rw [toMatrix₂Aux_apply, hG]
  rw [← hmat, det_toMatrix₂Aux_eq_basis_det_mul B b] at hdet
  exact isUnit_of_mul_isUnit_left hdet

variable [StrongRankCondition R] [Module.Free R M] [Module.Finite R M]

/-- **A family with a unit determinant of pairings is a basis.** If `M` is free of rank `card ι`
and the pairings `B (v i) (w j)` form a matrix of unit determinant, then `v` is a basis of `M`. -/
noncomputable def basisOfIsUnitDet (hG : ∀ i j, B (v i) (w j) = G i j) (hdet : IsUnit G.det)
    (hM : finrank R M = Fintype.card ι) : Basis ι R M :=
  have b : Basis ι R M := (finBasisOfFinrankEq R M hM).reindex (Fintype.equivFin ι).symm
  have h := (b.is_basis_iff_det (v := v)).mpr (isUnit_basis_det_of_isUnit_det hG hdet b)
  .mk h.1 h.2.ge

/-- The basis `LinearMap.basisOfIsUnitDet` is the family `v`. -/
@[simp]
theorem coe_basisOfIsUnitDet (hG : ∀ i j, B (v i) (w j) = G i j) (hdet : IsUnit G.det)
    (hM : finrank R M = Fintype.card ι) : ⇑(basisOfIsUnitDet hG hdet hM) = v := by
  rw [basisOfIsUnitDet, Basis.coe_mk]

/-- For a bilinear form, the Gram matrix of `B` in the basis `LinearMap.basisOfIsUnitDet` built
from the pairings of `v` with itself is the matrix `G` of those pairings. With `G` the standard
symplectic matrix `Matrix.J`, of unit determinant, this turns a family with symplectic Gram matrix
in a free module of the right rank into a symplectic basis. -/
theorem BilinForm.toMatrix_basisOfIsUnitDet {B : LinearMap.BilinForm R M}
    (hG : ∀ i j, B (v i) (v j) = G i j) (hdet : IsUnit G.det) (hM : finrank R M = Fintype.card ι) :
    LinearMap.BilinForm.toMatrix (basisOfIsUnitDet hG hdet hM) B = G := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, coe_basisOfIsUnitDet, hG]

end LinearMap
