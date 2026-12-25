/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The multiplicative Jordan–Chevalley decomposition in a basis

The matrix, in any basis, of the semisimple factor of an automorphism is the semisimple factor of
its matrix.

## Main results

* `LinearMap.GeneralLinearGroup.unitsMap_toMatrixAlgEquiv_semisimplePart`: the matrix of the
  semisimple factor.
-/

public section

namespace LinearMap.GeneralLinearGroup

variable {K V n : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype n]
  [DecidableEq n]

private theorem equivFun_comp_eq (b : Module.Basis n K V) (g : GeneralLinearGroup K V) :
    b.equivFun.toLinearMap.comp (g : Module.End K V) =
      (Matrix.GeneralLinearGroup.toLin
        (Units.map (LinearMap.toMatrixAlgEquiv b : Module.End K V →* Matrix n n K) g) :
          Module.End K (n → K)).comp b.equivFun.toLinearMap :=
  LinearMap.ext fun v ↦ by
    rw [Matrix.GeneralLinearGroup.coe_toLin, LinearMap.coe_unitsMap_toMatrixAlgEquiv]
    exact (LinearMap.toMatrix_mulVec_repr b b (g : Module.End K V) v).symm

/-- **The matrix of the semisimple factor** of an automorphism, in any basis, is the semisimple
factor of the matrix. -/
theorem unitsMap_toMatrixAlgEquiv_semisimplePart [PerfectField K] [FiniteDimensional K V]
    (b : Module.Basis n K V) (g : GeneralLinearGroup K V) :
    Units.map (LinearMap.toMatrixAlgEquiv b : Module.End K V →* Matrix n n K) (semisimplePart g) =
      Matrix.GeneralLinearGroup.semisimplePart
        (Units.map (LinearMap.toMatrixAlgEquiv b : Module.End K V →* Matrix n n K) g) := by
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [Matrix.GeneralLinearGroup.toLin_semisimplePart]
  refine Units.ext ((LinearMap.cancel_right b.equivFun.surjective).1 ?_)
  exact (equivFun_comp_eq b _).symm.trans
    (comp_semisimplePart_eq_of_comp_eq _ _ _ (equivFun_comp_eq b g))

end LinearMap.GeneralLinearGroup
