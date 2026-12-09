/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# The upper-unitriangular subgroup of `GL₂`

For a ring `R`, the upper-unitriangular subgroup `U₂(R)` of `GL₂(R)` consists of the matrices
`!![1, b; 0, 1]`, the values of `Matrix.GeneralLinearGroup.upperRightHom`. Since `0 ⋖ 1` in
`Fin 2`, the upper right entry of a product is the sum of the upper right entries, so
`!![1, b; 0, 1] ↦ b` is an injective group homomorphism to the additive group of `R`
(`TauCeti.UpperUnitriangularGroup.finTwoCoord`). In particular `U₂(R)` is commutative. A character
of `U₂(R)` is therefore the same as an additive character of `R`, which is how the Whittaker
characters of `GL₂` are built.

## Main definitions

* `TauCeti.UpperUnitriangularGroup.finTwoCoord`: the coordinate `!![1, b; 0, 1] ↦ b`.

## Main results

* `TauCeti.UpperUnitriangularGroup.finTwoCoord_injective`: the coordinate is injective.
* `TauCeti.UpperUnitriangularGroup.upperRightHom_mem`: `!![1, b; 0, 1]` lies in `U₂(R)`.
* `TauCeti.UpperUnitriangularGroup.instIsMulCommutativeFinTwo`: `U₂(R)` is commutative.
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R : Type*} [Ring R]

private theorem zero_covBy_one : (0 : Fin 2) ⋖ 1 :=
  ⟨Fin.zero_lt_one, fun c hc₁ hc₂ ↦ by omega⟩

/-- The upper right coordinate `!![1, b; 0, 1] ↦ b` of the upper-unitriangular subgroup of `GL₂`,
a group homomorphism to the additive group of `R`. -/
def finTwoCoord : upperUnitriangularGroup (Fin 2) R →* Multiplicative R where
  toFun u := Multiplicative.ofAdd (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)
  map_one' := by simp
  map_mul' u v := by rw [mul_apply_of_covBy u v zero_covBy_one, ofAdd_add]

@[simp]
theorem finTwoCoord_apply (u : upperUnitriangularGroup (Fin 2) R) :
    finTwoCoord u = Multiplicative.ofAdd (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) :=
  (rfl)

/-- An element of the upper-unitriangular subgroup of `GL₂` is determined by its upper right
entry. -/
theorem finTwoCoord_injective : Function.Injective (finTwoCoord (R := R)) := fun u v h ↦
  ext fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The upper-unitriangular subgroup of `GL₂` is commutative. -/
instance instIsMulCommutativeFinTwo : IsMulCommutative (upperUnitriangularGroup (Fin 2) R) :=
  ⟨⟨fun u v ↦ finTwoCoord_injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- The matrix `!![1, b; 0, 1]` is upper unitriangular. -/
theorem upperRightHom_mem (b : R) :
    GeneralLinearGroup.upperRightHom b ∈ upperUnitriangularGroup (Fin 2) R := by
  rw [mem_iff, isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [GeneralLinearGroup.upperRightHom]
  · fin_cases i <;> simp [GeneralLinearGroup.upperRightHom]

end TauCeti.UpperUnitriangularGroup
