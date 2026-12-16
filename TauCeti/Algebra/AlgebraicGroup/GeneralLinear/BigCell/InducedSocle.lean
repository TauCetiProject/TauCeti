/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.InducedSocle
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Scheme
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.Open
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints

/-!
# The big cell of `GLₙ` and the simple socle of its induced modules

Let `w` be a monotone ranking of the indices `Fin n`, and let `P⁻` be the closed subgroup of
`GLₙ` of the matrices that are block lower triangular for `w`
(`TauCeti.GeneralLinear.weightParabolicCoordinateHopfAlgebra`); for a strictly monotone `w` it is
the Borel subgroup `B⁻` of lower triangular matrices. Let `U⁺` be the group of upper unitriangular
matrices. The product map `P⁻ × U⁺ → GLₙ` is dominant: its image contains the block big cell, the
open subscheme of the matrices whose leading block minors are invertible, on which every matrix
is a product `(L D) U` of a block lower triangular and an upper unitriangular matrix.

This file proves the dominance over an integral domain, as the injectivity of the comorphism
`(f ⊗ g) ∘ Δ` of the product map, and deduces the highest weight theory of the modules induced
from `P⁻` to `GLₙ` over a field: for a character `χ` of `P⁻`, the induced module `Ind_{P⁻}^{GLₙ} χ`
has at most a line of `U⁺`-fixed vectors, and, when it is nonzero, a unique simple
subrepresentation, which is contained in every nonzero subrepresentation. For the Borel subgroup
`B⁻` these are the highest weight line and the simple socle of the induced module of highest
weight `χ`. In characteristic zero, where `GLₙ` is linearly reductive, a nonzero induced module is
simple, so it equals its socle.

The universal point of the block big cell is the coordinate map `O(GLₙ) → O(big cell)` of its
inclusion, which is injective over a domain
(`TauCeti.GeneralLinear.blockBigCellCoordinateMap_injective`). Its matrix has the regular
factorization `(L D) U` into the factors `TauCeti.GeneralLinear.blockBigCellLower`,
`TauCeti.GeneralLinear.blockBigCellDiag` and `TauCeti.GeneralLinear.blockBigCellUpper`, so the
universal point is a product of a point of `P⁻` and a point of `U⁺`, and
`LinearMap.injective_map_comp_comul_of_injective_convMul` applies.

## Main declarations

* `TauCeti.GeneralLinear.injective_map_weightParabolic_upperUnitriangular_comp_comul`: over a
  domain, the product map `P⁻ × U⁺ → GLₙ` is dominant.
* `TauCeti.GeneralLinear.finrank_fixedSubcomodule_leftWeightSubcomodule_weightParabolic_le_one`:
  the `U⁺`-fixed vectors of a module induced from `P⁻` form at most a line.
* `TauCeti.GeneralLinear.existsUnique_isAtom_le_leftWeightSubcomodule_weightParabolic` and
  `TauCeti.GeneralLinear.le_of_isAtom_of_le_leftWeightSubcomodule_weightParabolic`: a nonzero
  module induced from `P⁻` has a unique simple subrepresentation, contained in every nonzero
  subrepresentation.
* `TauCeti.GeneralLinear.isAtom_leftWeightSubcomodule_weightParabolic_of_charZero`: in
  characteristic zero a nonzero module induced from `P⁻` is simple.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.1.9, II.2.2 and II.2.3.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}

/-- For a monotone ranking `w`, the universal point of the block big cell is the product of a
point of the block lower triangular subgroup and a point of the upper unitriangular group. -/
private theorem exists_mul_eq_blockBigCellCoordinateMap (hw : Monotone w) :
    ∃ (x : WithConv (weightParabolicCoordinateHopfAlgebra R w →ₐ[R]
          BlockBigCellCoordinateAlgebra R w))
      (y : WithConv (UpperUnitriangular.coordinateHopfAlgebra R (Fin n) →ₐ[R]
          BlockBigCellCoordinateAlgebra R w)),
      toConv (x.ofConv.comp ((weightParabolicCoordinateMap R w).hom :
          coordinateHopfAlgebra R n →ₐ[R] weightParabolicCoordinateHopfAlgebra R w)) *
        toConv (y.ofConv.comp ((UpperUnitriangular.coordinateMap R n).hom :
          coordinateHopfAlgebra R n →ₐ[R] UpperUnitriangular.coordinateHopfAlgebra R (Fin n))) =
      toConv ((blockBigCellCoordinateMap R n w).comp
        (coordinateHopfAlgebraAlgEquiv R n).symm.toAlgHom) := by
  let A := CommAlgCat.of R (BlockBigCellCoordinateAlgebra R w)
  -- The factor `L D` is block lower triangular, and the factor `U` is upper unitriangular.
  have hLD : (blockBigCellLower R w * blockBigCellDiag R w).BlockTriangular
      (OrderDual.toDual ∘ w) :=
    (blockUnitriangular_blockBigCellLower R w).blockTriangular.mul
      (blockTriangular_blockBigCellDiag_toDual R w)
  have hU : (blockBigCellUpper R w).IsUpperUnitriangular := by
    have h := blockUnitriangular_blockBigCellUpper R w
    refine (Matrix.isUpperUnitriangular_iff _).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · rcases (hw hji.le).lt_or_eq with hlt | heq
      · exact h.blockTriangular hlt
      · rw [h.apply_of_eq heq.symm, Matrix.one_apply_ne hji.ne']
    · rw [h.apply_of_eq rfl, Matrix.one_apply_eq]
  have hdet : IsUnit (blockBigCellLower R w * blockBigCellDiag R w).det := by
    rw [Matrix.det_mul, (blockUnitriangular_blockBigCellLower R w).det_eq_one, one_mul]
    exact isUnit_det_blockBigCellDiag R w
  -- The corresponding points of `GLₙ`, of the parabolic subgroup and of the unitriangular group.
  let X : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) A :=
    (pointsMulEquiv (R := R) n).symm (Matrix.GeneralLinearGroup.mk'' _ hdet)
  have hX : X ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R n)
      (weightParabolicDefiningHopfIdeal R w) A := by
    rw [mem_weightParabolicDefiningPointsSubgroup_iff_blockTriangular, MulEquiv.apply_symm_apply]
    exact hLD
  obtain ⟨x, hx⟩ := hX
  let y : HopfAlgebra.points (R := R) (H := UpperUnitriangular.coordinateHopfAlgebra R (Fin n)) A :=
    (UpperUnitriangular.pointsMulEquiv R (Fin n)).symm
      ⟨hU.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU⟩
  refine ⟨x, y, ?_⟩
  rw [UpperUnitriangular.mapPointsFunctor_coordinateMap_app R n A y,
    weightParabolicCoordinateMap_def, ← CommHopfAlgCat.quotientPointsHom_apply]
  apply (pointsMulEquiv (R := R) n).injective
  apply Units.ext
  ext i j
  rw [map_mul, hx, MulEquiv.apply_symm_apply, pointsMulEquiv_apply, pointsMulEquiv_apply,
    Units.val_mul, UpperUnitriangular.pointToGeneralLinear_inclusionPoints,
    MulEquiv.apply_symm_apply, pointToGeneralLinear_apply]
  have hM := congrFun (congrFun
    (blockBigCellMatrix_eq_blockBigCellLower_mul_blockBigCellDiag_mul_blockBigCellUpper R w) i) j
  simpa [Matrix.GeneralLinearGroup.val_mk''] using hM.symm

/-- **The product map `P⁻ × U⁺ → GLₙ` is dominant** over an integral domain, for the subgroup
`P⁻` of the matrices that are block lower triangular for a monotone ranking `w` of the indices and
the group `U⁺` of upper unitriangular matrices: the comorphism `(f ⊗ g) ∘ Δ` of the product map
is injective, where `f` and `g` are the restrictions of functions to `P⁻` and to `U⁺`. -/
theorem injective_map_weightParabolic_upperUnitriangular_comp_comul [IsDomain R]
    (hw : Monotone w) :
    Function.Injective
      (TensorProduct.map
          ((weightParabolicCoordinateMap R w).hom.toCoalgHom :
            coordinateHopfAlgebra R n →ₗ[R] weightParabolicCoordinateHopfAlgebra R w)
          ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
            coordinateHopfAlgebra R n →ₗ[R] UpperUnitriangular.coordinateHopfAlgebra R (Fin n)) ∘ₗ
        Coalgebra.comul) := by
  obtain ⟨x, y, hxy⟩ := exists_mul_eq_blockBigCellCoordinateMap R hw
  refine LinearMap.injective_map_comp_comul_of_injective_convMul _ _
    x.ofConv.toLinearMap y.ofConv.toLinearMap ?_
  -- Passing to linear maps commutes with the convolution product and with composition, and the
  -- linear map of a restriction is the same through its algebra or its coalgebra morphism.
  have h : (toConv (x.ofConv.toLinearMap ∘ₗ
        ((weightParabolicCoordinateMap R w).hom.toCoalgHom :
          coordinateHopfAlgebra R n →ₗ[R] weightParabolicCoordinateHopfAlgebra R w)) *
      toConv (y.ofConv.toLinearMap ∘ₗ
        ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
          coordinateHopfAlgebra R n →ₗ[R] UpperUnitriangular.coordinateHopfAlgebra R (Fin n))) :
      WithConv (coordinateHopfAlgebra R n →ₗ[R] BlockBigCellCoordinateAlgebra R w)) =
      toConv ((blockBigCellCoordinateMap R n w).comp
        (coordinateHopfAlgebraAlgEquiv R n).symm.toAlgHom).toLinearMap := by
    simpa only [AlgHom.toLinearMap_convMul, AlgHom.comp_toLinearMap,
      BialgHom.toCoalgHom_toLinearMap, ← BialgHom.toAlgHom_toLinearMap,
      ← AlgHom.toLinearMap_eq_coe] using
      congrArg (fun p : WithConv (coordinateHopfAlgebra R n →ₐ[R]
        BlockBigCellCoordinateAlgebra R w) ↦ toConv p.ofConv.toLinearMap) hxy
  rw [h]
  exact (blockBigCellCoordinateMap_injective R n w).comp
    (coordinateHopfAlgebraAlgEquiv R n).symm.injective

section Field

variable (k : Type u) [Field k] (hw : Monotone w)
  {χ : GroupLike k (weightParabolicCoordinateHopfAlgebra k w)}
include hw

/-- **The highest weight line of a module induced to `GLₙ`.** Over a field, let `P⁻` be the
subgroup of `GLₙ` of the matrices that are block lower triangular for a monotone ranking `w` of
the indices, and `χ` a character of `P⁻`. The vectors of the induced module `Ind_{P⁻}^{GLₙ} χ`
fixed by the group `U⁺` of upper unitriangular matrices have dimension at most one. They have
dimension one when the induced module is nonzero, by
`GroupLike.finrank_fixedSubcomodule_leftWeightSubcomodule_eq_one_of_ne_bot`. -/
theorem finrank_fixedSubcomodule_leftWeightSubcomodule_weightParabolic_le_one :
    letI : Comodule k (UpperUnitriangular.coordinateHopfAlgebra k (Fin n))
        (χ.leftWeightSubcomodule (weightParabolicCoordinateMap k w).hom.toCoalgHom) :=
      Comodule.Corestrict (UpperUnitriangular.coordinateMap k n).hom.toCoalgHom
    Module.finrank k
      (Comodule.fixedSubcomodule k (UpperUnitriangular.coordinateHopfAlgebra k (Fin n))
        (χ.leftWeightSubcomodule (weightParabolicCoordinateMap k w).hom.toCoalgHom)) ≤ 1 :=
  GroupLike.finrank_fixedSubcomodule_leftWeightSubcomodule_le_one
    (injective_map_weightParabolic_upperUnitriangular_comp_comul k hw)

/-- **A simple subrepresentation of a module induced to `GLₙ` lies in every nonzero
subrepresentation.** Over a field, let `P⁻` be the subgroup of `GLₙ` of the matrices that are
block lower triangular for a monotone ranking `w` of the indices, and `χ` a character of `P⁻`. A
simple subrepresentation `S` of the induced module `Ind_{P⁻}^{GLₙ} χ` is contained in every
nonzero subrepresentation `W` of it. -/
theorem le_of_isAtom_of_le_leftWeightSubcomodule_weightParabolic
    {S W : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n)} (hS : IsAtom S)
    (hSχ : S ≤ χ.leftWeightSubcomodule (weightParabolicCoordinateMap k w).hom.toCoalgHom)
    (hW : W ≤ χ.leftWeightSubcomodule (weightParabolicCoordinateMap k w).hom.toCoalgHom)
    (hW₀ : W ≠ ⊥) : S ≤ W :=
  GroupLike.le_of_isAtom_of_le_leftWeightSubcomodule
    (UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (injective_map_weightParabolic_upperUnitriangular_comp_comul k hw) hS hSχ hW hW₀

/-- **The simple socle of a module induced to `GLₙ`.** Over a field, let `P⁻` be the subgroup of
`GLₙ` of the matrices that are block lower triangular for a monotone ranking `w` of the indices,
and `χ` a character of `P⁻`. A nonzero induced module `Ind_{P⁻}^{GLₙ} χ` has exactly one simple
subrepresentation. For a strictly monotone `w`, where `P⁻` is the Borel subgroup of lower
triangular matrices, this is the simple module of highest weight `χ`. -/
theorem existsUnique_isAtom_le_leftWeightSubcomodule_weightParabolic
    (hχ : χ.leftWeightSubcomodule (weightParabolicCoordinateMap k w).hom.toCoalgHom ≠ ⊥) :
    ∃! S : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n),
      IsAtom S ∧ S ≤ χ.leftWeightSubcomodule (weightParabolicCoordinateMap k w).hom.toCoalgHom :=
  GroupLike.existsUnique_isAtom_le_leftWeightSubcomodule
    (UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (injective_map_weightParabolic_upperUnitriangular_comp_comul k hw) hχ

/-- **Modules induced to `GLₙ` are simple in characteristic zero.** Over a field of
characteristic zero, let `P⁻` be the subgroup of `GLₙ` of the matrices that are block lower
triangular for a monotone ranking `w` of the indices, and `χ` a character of `P⁻`. A nonzero induced
module `Ind_{P⁻}^{GLₙ} χ` is simple, because `GLₙ` is linearly reductive. For a strictly monotone
`w` it is the simple module of highest weight `χ`: the induced module, its simple socle and the
simple module coincide. -/
theorem isAtom_leftWeightSubcomodule_weightParabolic_of_charZero [CharZero k]
    (hχ : χ.leftWeightSubcomodule (weightParabolicCoordinateMap k w).hom.toCoalgHom ≠ ⊥) :
    IsAtom (χ.leftWeightSubcomodule (weightParabolicCoordinateMap k w).hom.toCoalgHom) :=
  GroupLike.isAtom_leftWeightSubcomodule_of_isLinearlyReductive
    (UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (injective_map_weightParabolic_upperUnitriangular_comp_comul k hw)
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k n)) hχ

end Field

end TauCeti.GeneralLinear
