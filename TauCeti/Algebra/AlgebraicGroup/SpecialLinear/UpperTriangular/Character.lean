/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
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
* `TauCeti.SpecialLinear.UpperTriangular.genericMatrix_col_zero_mem_rightWeightSubcomodule`: the
  first-column entries of the generic matrix have right weight the first diagonal character.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and Definition 22.21.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.1.8 and II.2.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.SpecialLinear.UpperTriangular

universe u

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

variable {R n}

/-- **The first column has weight the first diagonal character.** Right multiplication by an
upper-triangular matrix `b` multiplies the first column by the first diagonal entry of `b`, so
every first-column entry `xᵢ₀` of the generic matrix of `SLₙ` is a function with
`f(g b) = χ₀(b) f(g)`. -/
theorem genericMatrix_col_zero_mem_rightWeightSubcomodule [NeZero n] (i : Fin n) :
    (GeneralLinear.genericMatrix R n).map (SpecialLinear.coordinateMap R n).hom i 0 ∈
      (diagonalGroupLike R n 0).rightWeightSubcomodule (coordinateMap R n).hom := by
  -- The restriction to the subgroup, as a linear map, is the coordinate morphism.
  have hq (x : SpecialLinear.coordinateHopfAlgebra R n) :
      ((coordinateMap R n).hom.toCoalgHom : _ →ₗ[R] coordinateHopfAlgebra R n) x =
        (coordinateMap R n).hom x := by
    simp only [LinearMap.coe_ofClass, BialgHom.coe_toCoalgHom]
  rw [GroupLike.mem_rightWeightSubcomodule, ← SpecialLinear.coefficientMatrix_basisFun,
    Comodule.comul_coefficientMatrix_eq_sum, map_sum,
    Finset.sum_eq_single 0 (fun l _ hl ↦ ?_) fun h ↦ absurd (Finset.mem_univ _) h]
  · rw [LinearMap.lTensor_tmul, SpecialLinear.coefficientMatrix_basisFun, Matrix.map_apply,
      Matrix.map_apply, hq, val_diagonalGroupLike]
  · rw [LinearMap.lTensor_tmul, SpecialLinear.coefficientMatrix_basisFun, Matrix.map_apply,
      Matrix.map_apply, hq,
      coordinateMap_coordinateMap_genericMatrix_eq_zero_of_lt (Fin.pos_iff_ne_zero.mpr hl),
      TensorProduct.tmul_zero]

end TauCeti.SpecialLinear.UpperTriangular
