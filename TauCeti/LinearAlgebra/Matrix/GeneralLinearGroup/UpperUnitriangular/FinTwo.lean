/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.AdjacentQuotient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semisimple

/-!
# The upper-unitriangular subgroup of `GL₂`

For a ring `R`, the upper-unitriangular subgroup `U₂(R)` of `GL₂(R)` consists of the matrices
`!![1, b; 0, 1]`, the values of `Matrix.GeneralLinearGroup.upperRightHom`. The upper right entry
is the only entry of the first superdiagonal, so `TauCeti.UpperUnitriangularGroup.adjacentHom`
makes `!![1, b; 0, 1] ↦ b` an injective group homomorphism to the additive group of `R`
(`TauCeti.UpperUnitriangularGroup.finTwoCoord`). In particular `U₂(R)` is commutative, and an
additive character of `R` pulls back along this coordinate to a character of `U₂(R)`, which is how
the Whittaker characters of `GL₂` are built.

## Main definitions

* `TauCeti.UpperUnitriangularGroup.finTwoCoord`: the coordinate `!![1, b; 0, 1] ↦ b`.

## Main results

* `Matrix.upperUnitriangular_sub_one_sq_eq_zero_fin_two`: `(!![1, b; 0, 1] - 1) ^ 2 = 0`.
* `TauCeti.upperRightHom_eq_transvectionUnit`: `!![1, b; 0, 1]` is the transvection `1 + b E₀₁`.
* `TauCeti.UpperUnitriangularGroup.finTwoCoord_injective`: the coordinate is injective.
* `TauCeti.UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup`: `!![1, b; 0, 1]`
  lies in `U₂(R)`.
* `TauCeti.UpperUnitriangularGroup.finTwoCoord_upperRightHom`: the coordinate of
  `!![1, b; 0, 1]` is `b`.
* `TauCeti.UpperUnitriangularGroup.upperRightHom_toAdd_finTwoCoord`: every element of `U₂(R)` is
  `!![1, b; 0, 1]` for its coordinate `b`.
* `TauCeti.UpperUnitriangularGroup.finTwoCoord_surjective`: the coordinate is surjective.
* `TauCeti.UpperUnitriangularGroup.instIsMulCommutativeFinTwo`: `U₂(R)` is commutative.
* `TauCeti.UpperUnitriangularGroup.isSemisimple_upperRightHom_iff`: over a field, `!![1, b; 0, 1]`
  is semisimple exactly when `b = 0`.
-/

public section

open Matrix

namespace Matrix

/-- An upper unitriangular `2 × 2` matrix minus the identity has square zero. -/
theorem upperUnitriangular_sub_one_sq_eq_zero_fin_two {R : Type*} [Ring R] (b : R) :
    (!![1, b; 0, 1] - 1) ^ 2 = 0 := by
  rw [one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]

end Matrix

namespace TauCeti

variable {R : Type*} [Ring R]

/-- The matrix `!![1, b; 0, 1]` is the transvection `1 + b E₀₁`. -/
theorem upperRightHom_eq_transvectionUnit (b : R) :
    GeneralLinearGroup.upperRightHom b = transvectionUnit (by decide : (0 : Fin 2) ≠ 1) b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.upperRightHom, Matrix.single]

namespace UpperUnitriangularGroup

/-- The upper right coordinate `!![1, b; 0, 1] ↦ b` of the upper-unitriangular subgroup of `GL₂`,
a group homomorphism to the additive group of `R`: the only coordinate of
`TauCeti.UpperUnitriangularGroup.adjacentHom`. -/
def finTwoCoord : upperUnitriangularGroup (Fin 2) R →* Multiplicative R :=
  (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ R) 0)).comp
    (adjacentHom R 1)

@[simp]
theorem finTwoCoord_apply (u : upperUnitriangularGroup (Fin 2) R) :
    finTwoCoord u = Multiplicative.ofAdd (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) := by
  simp [finTwoCoord, toAdd_adjacentHom_apply]

/-- An element of the upper-unitriangular subgroup of `GL₂` is determined by its upper right
entry. -/
theorem finTwoCoord_injective : Function.Injective (finTwoCoord (R := R)) := fun u v h ↦
  ext fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The upper-unitriangular subgroup of `GL₂` is commutative. -/
instance instIsMulCommutativeFinTwo : IsMulCommutative (upperUnitriangularGroup (Fin 2) R) :=
  ⟨⟨fun u v ↦ finTwoCoord_injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- The matrix `!![1, b; 0, 1]` is upper unitriangular. -/
theorem upperRightHom_mem_upperUnitriangularGroup (b : R) :
    GeneralLinearGroup.upperRightHom b ∈ upperUnitriangularGroup (Fin 2) R :=
  upperRightHom_eq_transvectionUnit b ▸
    transvectionUnit_mem_upperUnitriangularGroup (by decide : (0 : Fin 2) < 1) b

/-- The coordinate of `!![1, b; 0, 1]` is `b`. -/
theorem finTwoCoord_upperRightHom (b : R) :
    finTwoCoord ⟨GeneralLinearGroup.upperRightHom b, upperRightHom_mem_upperUnitriangularGroup b⟩ =
      Multiplicative.ofAdd b := by
  simp

/-- Every element of the upper-unitriangular subgroup of `GL₂` is `!![1, b; 0, 1]` for its
coordinate `b`. -/
theorem upperRightHom_toAdd_finTwoCoord (u : upperUnitriangularGroup (Fin 2) R) :
    GeneralLinearGroup.upperRightHom (finTwoCoord u).toAdd = u :=
  congrArg Subtype.val <| finTwoCoord_injective (a₂ := u)
    (finTwoCoord_upperRightHom (finTwoCoord u).toAdd)

/-- Every element of `R` is the coordinate of an element of the upper-unitriangular subgroup of
`GL₂`. -/
theorem finTwoCoord_surjective : Function.Surjective (finTwoCoord (R := R)) := fun b ↦
  ⟨⟨_, upperRightHom_mem_upperUnitriangularGroup b.toAdd⟩, finTwoCoord_upperRightHom _⟩

/-- Over a field, the unipotent matrix `!![1, b; 0, 1]` is semisimple exactly when `b = 0`. -/
theorem isSemisimple_upperRightHom_iff {K : Type*} [Field K] {b : K} :
    Module.End.IsSemisimple
      (GeneralLinearGroup.upperRightHom b : Matrix (Fin 2) (Fin 2) K).mulVecLin ↔ b = 0 := by
  rw [← GeneralLinearGroup.isSemisimple_toLin_iff]
  refine ⟨fun h ↦ GeneralLinearGroup.injective_upperRightHom ?_, fun h ↦ ?_⟩
  · refine GeneralLinearGroup.toLin.injective ?_
    rw [h.eq_one_of_isUnipotent
      (isUnipotent_toLin ⟨_, upperRightHom_mem_upperUnitriangularGroup b⟩),
      AddChar.map_zero_eq_one, map_one]
  · rw [h, AddChar.map_zero_eq_one, map_one]
    exact LinearMap.GeneralLinearGroup.isSemisimple_one

end UpperUnitriangularGroup

end TauCeti
