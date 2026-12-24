/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Triangular

/-!
# The diagonal characters of the upper-triangular subgroup of `SLₙ`

Let `B ⊆ SLₙ` be the closed subgroup scheme of upper-triangular matrices, over a commutative ring
`R`. The `i`-th diagonal entry is a character of `B`: restricted to `B`, the generic matrix is
upper triangular, so in `Δ xᵢᵢ = ∑ₗ xᵢₗ ⊗ xₗᵢ` only the term `xᵢᵢ ⊗ xᵢᵢ` survives. This file
records these characters as group-like elements of the coordinate Hopf algebra of `B`.

Right multiplication by an upper-triangular matrix `b` multiplies the first column of a matrix by
the first diagonal entry of `b`. Hence the first-column entries `xᵢ₀` of the generic matrix of
`SLₙ` are functions `f` with `f(g b) = χ₀(b) f(g)`, where `χ₀` is the first diagonal character:
they span the lowest layer of the functions that are induced from the characters of `B`.

## Main declarations

* `TauCeti.SpecialLinear.UpperTriangular.diagonalGroupLike`: the `i`-th diagonal entry, as a
  group-like element of the coordinate Hopf algebra of the upper-triangular subgroup.
* `TauCeti.SpecialLinear.UpperTriangular.val_characterValue_diagonalGroupLike`: its value at a
  point of the subgroup is the `i`-th diagonal entry of the matrix of the point.
* `TauCeti.SpecialLinear.UpperTriangular.genericMatrix_col_zero_mem_rightWeightSubcomodule`: the
  first-column entries of the generic matrix have right weight the first diagonal character.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and Definition 22.21.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.1.8 and II.2.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.SpecialLinear.UpperTriangular

universe u w

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] GeneralLinear.standardComodule SpecialLinear.standardComodule

/-- The `i`-th diagonal character of the upper-triangular subgroup of `SLₙ`: the image of the
generic diagonal entry `xᵢᵢ` in the coordinate Hopf algebra of the subgroup, where it is
group-like. On points it sends an upper-triangular matrix to its `i`-th diagonal entry. -/
noncomputable def diagonalGroupLike (i : Fin n) : GroupLike R (coordinateHopfAlgebra R n) where
  val := (coordinateMap R n).hom
    ((SpecialLinear.coordinateMap R n).hom (GeneralLinear.genericMatrix R n i i))
  isGroupLikeElem_val := by
    -- Restricted to the subgroup, the standard comodule has an upper-triangular coefficient
    -- matrix, whose diagonal entries are these elements.
    let _ : Comodule R (coordinateHopfAlgebra R n) (Fin n → R) :=
      Comodule.Corestrict (coordinateMap R n).hom.toCoalgHom
    have h := (Pi.basisFun R (Fin n)).isGroupLikeElem_coefficientMatrix_diag_of_isUpperTriangular
      (C := coordinateHopfAlgebra R n) (fun k l hkl ↦ by
        rw [Comodule.coefficientMatrix_corestrict, SpecialLinear.coefficientMatrix_basisFun]
        exact coordinateMap_coordinateMap_genericMatrix_eq_zero_of_lt hkl) i
    rw [Comodule.coefficientMatrix_corestrict, SpecialLinear.coefficientMatrix_basisFun] at h
    exact h

/-- The `i`-th diagonal character is the image of the generic diagonal entry `xᵢᵢ`. -/
@[simp]
theorem val_diagonalGroupLike (i : Fin n) :
    (diagonalGroupLike R n i : coordinateHopfAlgebra R n) =
      (coordinateMap R n).hom
        ((SpecialLinear.coordinateMap R n).hom (GeneralLinear.genericMatrix R n i i)) :=
  (rfl)

/-- **The diagonal characters on points.** The value of the `i`-th diagonal character at a point
of the upper-triangular subgroup of `SLₙ` is the `i`-th diagonal entry of the matrix of the
point. -/
theorem val_characterValue_diagonalGroupLike {A : Type w} [CommRing A] [Algebra R A] (i : Fin n)
    (h : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A)) :
    ((diagonalGroupLike R n i).characterValue A h : A) =
      ((pointsMulEquiv R n (A := A) h : Matrix.SpecialLinearGroup (Fin n) A) :
        Matrix (Fin n) (Fin n) A) i i := by
  -- Pass to the matrix of the underlying point of `SLₙ`, whose entries are values of the point:
  -- both sides are then the value of `h` at the image of `xᵢᵢ`.
  rw [← pointsMulEquiv_coe, SpecialLinear.coe_pointsMulEquiv_apply,
    CommHopfAlgCat.quotientPointsHom_apply_apply]
  simp

variable {R n}

/-- **The first column has weight the first diagonal character.** Right multiplication by an
upper-triangular matrix `b` multiplies the first column by the first diagonal entry of `b`, so
every first-column entry `xᵢ₀` of the generic matrix of `SLₙ` is a function with
`f(g b) = χ₀(b) f(g)`. -/
theorem genericMatrix_col_zero_mem_rightWeightSubcomodule [NeZero n] (i : Fin n) :
    (GeneralLinear.genericMatrix R n).map (SpecialLinear.coordinateMap R n).hom i 0 ∈
      (diagonalGroupLike R n 0).rightWeightSubcomodule (coordinateMap R n).hom := by
  rw [GroupLike.mem_rightWeightSubcomodule, ← SpecialLinear.coefficientMatrix_basisFun,
    Comodule.comul_coefficientMatrix_eq_sum, map_sum, SpecialLinear.coefficientMatrix_basisFun]
  -- Restricting the second factor of `Δ xᵢ₀ = ∑ₗ xᵢₗ ⊗ xₗ₀` to the subgroup kills every term
  -- with `l ≠ 0`.
  simp only [LinearMap.lTensor_tmul, LinearMap.coe_ofClass, BialgHom.coe_toCoalgHom,
    Matrix.map_apply, val_diagonalGroupLike]
  refine Finset.sum_eq_single 0 (fun l _ hl ↦ ?_) fun h ↦ absurd (Finset.mem_univ _) h
  rw [coordinateMap_coordinateMap_genericMatrix_eq_zero_of_lt (Fin.pos_iff_ne_zero.mpr hl),
    TensorProduct.tmul_zero]

end TauCeti.SpecialLinear.UpperTriangular
