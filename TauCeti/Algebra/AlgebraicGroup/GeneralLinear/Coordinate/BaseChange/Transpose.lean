/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Transpose

/-!
# Transposition and determinant twists under base change

The base-change map on general linear coordinate rings commutes with transposition and carries
every integral power of the determinant character to the same power over the new base.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

/-- The map on general linear coordinate rings
commutes with transposition. -/
@[simp]
theorem coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_transpose
    (F : coordinateHopfAlgebra R n) :
    coordinateHopfAlgebraBaseChangeBialgEquiv R S n
        (1 ⊗ₜ[R] transposeCoordinateAlgEquiv R n F) =
      transposeCoordinateAlgEquiv S n
        (coordinateHopfAlgebraBaseChangeBialgEquiv R S n (1 ⊗ₜ[R] F)) := by
  let : Algebra R (coordinateHopfAlgebra S n) := Algebra.compHom _ (algebraMap R S)
  let : IsScalarTower R S (coordinateHopfAlgebra S n) := .of_algebraMap_eq' rfl
  let g := (coordinateHopfAlgebraBaseChangeBialgEquiv R S n).toAlgEquiv.toAlgHom.restrictScalars R
  let φ := g.comp (Algebra.TensorProduct.includeRight :
    coordinateHopfAlgebra R n →ₐ[R] S ⊗[R] coordinateHopfAlgebra R n)
  have h : φ.comp (transposeCoordinateAlgEquiv R n).toAlgHom =
      ((transposeCoordinateAlgEquiv S n).toAlgHom.restrictScalars R).comp φ := by
    apply coordinateHopfAlgebra_algHom_ext R n
    intro i j
    simp only [φ, g, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
      AlgEquiv.coe_toAlgHom, BialgEquiv.coe_toAlgEquiv, Algebra.TensorProduct.includeRight_apply,
      transposeCoordinateAlgEquiv_X]
    rw [coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X R S n j i,
      coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X R S n i j,
      transposeCoordinateAlgEquiv_X]
  exact DFunLike.congr_fun h F

/-- Scalar extension carries the determinant character, including negative powers, to the
corresponding character over the new base ring. -/
@[simp]
theorem coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_determinantGroupLike_zpow (k : ℤ) :
    coordinateHopfAlgebraBaseChangeBialgEquiv R S n
        (1 ⊗ₜ[R] ((determinantGroupLike R n ^ k : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n)) =
      ((determinantGroupLike S n ^ k : GroupLike S (coordinateHopfAlgebra S n)) :
        coordinateHopfAlgebra S n) := by
  let : Algebra R (coordinateHopfAlgebra S n) := Algebra.compHom _ (algebraMap R S)
  let : IsScalarTower R S (coordinateHopfAlgebra S n) := .of_algebraMap_eq' rfl
  let e := coordinateHopfAlgebraBaseChangeBialgEquiv R S n
  let φ := (e.toAlgEquiv.toAlgHom.restrictScalars R).comp
    (Algebra.TensorProduct.includeRight :
      coordinateHopfAlgebra R n →ₐ[R] S ⊗[R] coordinateHopfAlgebra R n)
  have hmatrix : φ.mapMatrix (genericMatrix R n) = genericMatrix S n := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, φ, e, AlgHom.comp_apply,
      AlgHom.coe_restrictScalars',
      AlgEquiv.coe_toAlgHom, BialgEquiv.coe_toAlgEquiv, Algebra.TensorProduct.includeRight_apply,
      genericMatrix_apply]
    exact coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X R S n i j
  have hdet : φ (determinantGroupLike R n : coordinateHopfAlgebra R n) =
      (determinantGroupLike S n : coordinateHopfAlgebra S n) := by
    rw [← det_genericMatrix, ← det_genericMatrix, φ.map_det, hmatrix]
  have h : Units.map φ.toMonoidHom (GroupLike.toUnits R (determinantGroupLike R n)) =
      GroupLike.toUnits S (determinantGroupLike S n) := Units.ext hdet
  have hp := congrArg Units.val (congrArg (· ^ k) h)
  rw [← map_zpow, ← map_zpow (GroupLike.toUnits R) (determinantGroupLike R n),
    ← map_zpow (GroupLike.toUnits S) (determinantGroupLike S n)] at hp
  exact hp

end TauCeti.GeneralLinear
