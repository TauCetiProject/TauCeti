/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HomogeneousChart.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Tangent
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Gauge

/-!
# The big cell of the flag variety of `GLₙ` as a chart

The group `N₊` of upper unitriangular matrices is the big cell of the flag variety `B₋ \ GLₙ`, for
the group `B₋` of lower triangular matrices, over every commutative ring. This file shows that the
inclusion of `N₊` is a chart in the sense of `LieSubalgebra.IsHomogeneousChart`, for the Lie algebra
of lower triangular matrices. The Lie algebra of `GLₙ` is the dual of the cotangent space at the
identity; subalgebras of matrices are pulled back to it along
`TauCeti.GeneralLinear.cotangentDualMatrixLieEquiv`.

On this chart a strictly upper triangular matrix acts by its left-invariant vector field, without
correction (`LieSubalgebra.IsHomogeneousChart.vectorField_dualCotangentMap`). A diagonal matrix with
entries `yᵢ` acts by the vector field `∑_{i < j} (yⱼ - yᵢ) x_ij ∂/∂x_ij` of the conjugation by the
torus, and its correction is constant.

## Main definitions

* `TauCeti.GeneralLinear.comapLowerTriangularDiag`: the diagonal part of an element of the Lie
  algebra of `B₋`.

## Main results

* `TauCeti.GeneralLinear.isHomogeneousChart_upperUnitriangular`: the big cell is a chart.
* `TauCeti.GeneralLinear.comap_strictUpperTriangular_toSubmodule_eq_range`: the Lie algebra of `N₊`
  consists of the strictly upper triangular matrices.
* `TauCeti.GeneralLinear.vectorField_diagonal_eq` and
  `TauCeti.GeneralLinear.correction_diagonal_eq`: the action of the diagonal matrices.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §5.2.
-/

public section

noncomputable section

open scoped TensorProduct
open WithConv Derivation TauCeti.Bialgebra

namespace TauCeti.GeneralLinear

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **The Lie algebra of the upper unitriangular group** consists of the strictly upper triangular
matrices. -/
theorem comap_strictUpperTriangular_toSubmodule_eq_range :
    ((strictUpperTriangular R (Fin n)).comap (cotangentDualMatrixLieEquiv R n).toLieHom).toSubmodule
      = LinearMap.range (dualCotangentMap (UpperUnitriangular.coordinateMap R n).hom) := by
  ext x
  rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
    cotangentDualMatrixLieEquiv_apply, cotangentDualMatrixEquiv_apply, LinearMap.mem_range]
  refine ⟨fun hx ↦ ⟨(cotangentLinearEquiv (B := R)).symm
    ((UpperUnitriangular.tangentCoordinatesEquiv R (Fin n)).symm
      fun ij ↦ tangentMatrix n (cotangentLinearEquiv (B := R) x) ij.val.1 ij.val.2),
    cotangentDualMatrixEquiv.injective ?_⟩, ?_⟩
  · rw [cotangentDualMatrixEquiv_apply, cotangentDualMatrixEquiv_apply,
      cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply]
    exact UpperUnitriangular.tangentMatrix_derivationComp_coordinateMap_tangentCoordinatesEquiv_symm
      (mem_upperTriangular_iff_blockTriangular.mp (strictUpperTriangular_le_upperTriangular hx))
      (apply_diag_eq_zero_of_mem_strictUpperTriangular hx)
  · rintro ⟨y, rfl⟩
    refine mem_strictUpperTriangular_iff.mpr fun i j hij ↦ ?_
    rw [cotangentLinearEquiv_dualCotangentMap,
      UpperUnitriangular.tangentMatrix_derivationComp_coordinateMap, dite_eq_right hij.not_gt]

/-- The Lie algebras of the upper unitriangular and the lower triangular group are complementary. -/
theorem isCompl_comap_strictUpperTriangular_comap_lowerTriangular :
    IsCompl
      ((strictUpperTriangular R (Fin n)).comap
        (cotangentDualMatrixLieEquiv R n).toLieHom).toSubmodule
      ((lowerTriangular R (Fin n)).comap (cotangentDualMatrixLieEquiv R n).toLieHom).toSubmodule :=
  (Submodule.orderIsoMapComap (cotangentDualMatrixLieEquiv R n).toLinearEquiv).symm.isCompl
    isCompl_strictUpperTriangular_lowerTriangular

/-- **The big cell of the flag variety of `GLₙ` is a chart**: the inclusion of the upper
unitriangular group is a chart of `B₋ \ GLₙ` for the group `B₋` of lower triangular matrices. -/
theorem isHomogeneousChart_upperUnitriangular :
    ((lowerTriangular R (Fin n)).comap
      (cotangentDualMatrixLieEquiv R n).toLieHom).IsHomogeneousChart
        (toConv ((UpperUnitriangular.coordinateMap R n).hom : coordinateHopfAlgebra R n →ₐ[R]
          UpperUnitriangular.coordinateHopfAlgebra R (Fin n))) :=
  BialgHom.isHomogeneousChart_toConv _
    (BialgHom.dualCotangentMap_injective_of_surjective _
      (UpperUnitriangular.coordinateMap_surjective R n))
    (comap_strictUpperTriangular_toSubmodule_eq_range R n ▸
      isCompl_comap_strictUpperTriangular_comap_lowerTriangular R n)

/-- The diagonal part of a lower triangular matrix, as a homomorphism from the Lie algebra of the
lower triangular subgroup of `GLₙ` to `R^n`. -/
def comapLowerTriangularDiag :
    (lowerTriangular R (Fin n)).comap (cotangentDualMatrixLieEquiv R n).toLieHom →ₗ⁅R⁆ Fin n → R :=
  (lowerTriangularDiag R (Fin n)).comp
    { toFun x := ⟨cotangentDualMatrixLieEquiv R n x, (LieSubalgebra.mem_comap _ _).mp x.property⟩
      map_add' x y := Subtype.ext (by simp)
      map_smul' r x := Subtype.ext (by simp)
      map_lie' {x y} := Subtype.ext (by
        simp only [LieSubalgebra.coe_bracket, LieEquiv.map_lie]) }

variable {R n}

@[simp]
theorem comapLowerTriangularDiag_apply
    (x : (lowerTriangular R (Fin n)).comap (cotangentDualMatrixLieEquiv R n).toLieHom) :
    comapLowerTriangularDiag R n x = (cotangentDualMatrixEquiv x.val).diag := by
  simp [comapLowerTriangularDiag]

/-- Diagonal matrices lie in the Lie algebra of the lower triangular subgroup of `GLₙ`. -/
theorem cotangentDualMatrixEquiv_symm_diagonal_mem (y : Fin n → R) :
    cotangentDualMatrixEquiv.symm (Matrix.diagonal y) ∈
      (lowerTriangular R (Fin n)).comap (cotangentDualMatrixLieEquiv R n).toLieHom := by
  rw [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, cotangentDualMatrixLieEquiv_apply,
    LinearEquiv.apply_symm_apply]
  exact diagonalCartan_le_lowerTriangular (diagonal_mem_diagonalCartan y)

private theorem vectorField_diagonal_and_correction_diagonal (y : Fin n → R) :
    (isHomogeneousChart_upperUnitriangular R n).vectorField
        (cotangentDualMatrixEquiv.symm (Matrix.diagonal y)) =
      (MvPolynomial.mkDerivation R fun i : UpperUnitriangular.Index (Fin n) ↦
        (y i.val.2 - y i.val.1) • MvPolynomial.X i).conjAlgEquiv
          (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n)) ∧
    (isHomogeneousChart_upperUnitriangular R n).correction
        (cotangentDualMatrixEquiv.symm (Matrix.diagonal y)) =
      1 ⊗ₜ ⟨_, cotangentDualMatrixEquiv_symm_diagonal_mem y⟩ := by
  refine (isHomogeneousChart_upperUnitriangular R n).vectorField_eq_and_correction_eq ?_
  let B := UpperUnitriangular.coordinateHopfAlgebra R (Fin n)
  set D := (MvPolynomial.mkDerivation R fun i : UpperUnitriangular.Index (Fin n) ↦
    (y i.val.2 - y i.val.1) • MvPolynomial.X (R := R) i).conjAlgEquiv
      (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n)) with hD
  set g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B) :=
    toConv ((UpperUnitriangular.coordinateMap R n).hom : coordinateHopfAlgebra R n →ₐ[R] B) with hg
  -- in terms of the generic matrix `G`, the claim is `D G + y G = G y`
  let Y : Matrix (Fin n) (Fin n) B := (Matrix.diagonal y).map (algebraMap R B)
  have hG (i j : Fin n) : (pointsMulEquiv n g : Matrix (Fin n) (Fin n) B) i j =
      UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n)
        (UpperUnitriangular.genericMatrix R (Fin n) i j) := by
    rw [pointsMulEquiv_apply, pointToGeneralLinear_apply, hg, ofConv_toConv, BialgHom.coe_toAlgHom,
      UpperUnitriangular.coordinateMap_genericMatrix_apply]
  have key : (pointsMulEquiv n g : Matrix (Fin n) (Fin n) B).map D +
      Y * (pointsMulEquiv n g : Matrix (Fin n) (Fin n) B) = pointsMulEquiv n g * Y := by
    ext i j
    have hY : Y = Matrix.diagonal fun i ↦ algebraMap R B (y i) := by
      simp [Y, Matrix.diagonal_map]
    rw [hY, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hG, hD,
      conjAlgEquiv_apply, AlgEquiv.symm_apply_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [UpperUnitriangular.genericMatrix_apply_of_lt R _ h, MvPolynomial.mkDerivation_X,
        _root_.map_smul, Algebra.smul_def, map_sub]
      ring
    · simp
    · simp [UpperUnitriangular.genericMatrix_apply_eq_zero_of_gt R _ h]
  apply (tangentScalarExtensionEquiv (R := R) (A := coordinateHopfAlgebra R n) (B := B)).injective
  apply (tangentLinearEquivMatrix n).injective
  rw [map_add, map_add, tangentScalarExtensionEquiv_scalarExtensionLogDeriv,
    tangentScalarExtensionEquiv_adjointLieAut, LieHom.baseChange_tmul, LieSubalgebra.coe_incl]
  simp only [tangentLinearEquivMatrix_apply, tangentMatrix_pointRightLogDeriv,
    tangentMatrix_adDerivation, counitPointsMulEquiv_pointsMulEquiv_symm,
    tangentMatrix_tangentScalarExtensionEquiv_one_tmul, LinearEquiv.apply_symm_apply,
    matrixRightLogDeriv_def]
  rw [← key, add_mul, Matrix.mul_assoc Y, Units.mul_inv, mul_one]

/-- **The vector field of a diagonal matrix** with entries `yᵢ` on the big cell is
`∑_{i < j} (yⱼ - yᵢ) x_ij ∂/∂x_ij`, the infinitesimal conjugation by the torus. -/
theorem vectorField_diagonal_eq (y : Fin n → R) :
    (isHomogeneousChart_upperUnitriangular R n).vectorField
        (cotangentDualMatrixEquiv.symm (Matrix.diagonal y)) =
      (MvPolynomial.mkDerivation R fun i : UpperUnitriangular.Index (Fin n) ↦
        (y i.val.2 - y i.val.1) • MvPolynomial.X i).conjAlgEquiv
          (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n)) :=
  (vectorField_diagonal_and_correction_diagonal y).1

/-- **The correction of a diagonal matrix** on the big cell is the constant function with this
value. -/
theorem correction_diagonal_eq (y : Fin n → R) :
    (isHomogeneousChart_upperUnitriangular R n).correction
        (cotangentDualMatrixEquiv.symm (Matrix.diagonal y)) =
      1 ⊗ₜ ⟨_, cotangentDualMatrixEquiv_symm_diagonal_mem y⟩ :=
  (vectorField_diagonal_and_correction_diagonal y).2

end TauCeti.GeneralLinear
