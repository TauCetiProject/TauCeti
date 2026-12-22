/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Sign operators on a graded module

Let `M` be a module graded by an additive group `X`, and `B : X × Y → ℤ` a bilinear pairing. An
element `y` of `Y` acts on `M` by the sign `(-1)^B(μ, y)` in degree `μ`. These operators form an
action of `Y`, and an operator that shifts the degrees by `ν` commutes with the operator of `y` up
to `(-1)^B(ν, y)`. For the pairing of the weight and coweight lattices of a Cartan datum they will
be used to compare the quantized enveloping algebras at the parameters `v` and `-v`.

## Main definitions

* `TauCeti.InternalGrading.signOperator`: the sign operators of a graded module.

## Main results

* `TauCeti.InternalGrading.signOperator_mul_of_forall_mem`: the commutation with an operator that
  shifts the degrees.
-/

public section

noncomputable section

namespace TauCeti.InternalGrading

variable {X Y R M : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [Ring R]
  [AddCommGroup M] [Module R M] (G : InternalGrading R M X) (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

private def signOperatorAux (y : Y) : M →ₗ[R] M :=
  (G.coarsen (B.flip y)).koszulTwist 1

private theorem signOperatorAux_apply {μ : X} {m : M} (hm : m ∈ G.piece μ) (y : Y) :
    signOperatorAux G B y m = ((B μ y).negOnePow : ℤ) • m := by
  rw [signOperatorAux, InternalGrading.koszulTwist_one_apply_of_mem _
    (InternalGrading.mem_coarsen_of_mem G _ hm), Int.cast_smul_eq_zsmul]
  rfl

/-- The sign operators of a module graded by `X`: `y` acts in degree `μ` by
`(-1)^B(μ, y)`. -/
def signOperator : Multiplicative Y →* Module.End R M where
  toFun y := signOperatorAux G B y.toAdd
  map_one' := G.linearMap_ext fun μ m hm => by simp [signOperatorAux_apply G B hm]
  map_mul' y z := G.linearMap_ext fun μ m hm => by
    rw [mul_apply_eq_comp, signOperatorAux_apply G B hm, signOperatorAux_apply G B hm,
      map_zsmul, signOperatorAux_apply G B hm, smul_smul, toAdd_mul, map_add, Int.negOnePow_add,
      Units.val_mul, mul_comm]

theorem signOperator_apply {μ : X} {m : M} (hm : m ∈ G.piece μ) (y : Y) :
    G.signOperator B (.ofAdd y) m = ((B μ y).negOnePow : ℤ) • m :=
  signOperatorAux_apply G B hm y

/-- The sign operators preserve the degrees. -/
theorem signOperator_mem {μ : X} {m : M} (hm : m ∈ G.piece μ) (y : Y) :
    G.signOperator B (.ofAdd y) m ∈ G.piece μ := by
  rw [signOperator_apply G B hm]
  exact zsmul_mem hm _

/-- The sign operators are involutions. -/
@[simp]
theorem signOperator_mul_self (y : Multiplicative Y) :
    G.signOperator B y * G.signOperator B y = 1 := by
  refine G.linearMap_ext fun μ m hm => ?_
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
  rw [mul_apply_eq_comp, signOperator_apply G B hm, map_zsmul, signOperator_apply G B hm,
    smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, one_apply_eq_self]

/-- An operator that raises the degrees by `ν` commutes with the sign operator of `y` up to the sign
`(-1)^B(ν, y)`. -/
theorem signOperator_mul_of_forall_mem {ν : X} {T : Module.End R M}
    (hT : ∀ (μ : X), ∀ m ∈ G.piece μ, T m ∈ G.piece (ν + μ)) (y : Y) :
    G.signOperator B (.ofAdd y) * T =
      ((B ν y).negOnePow : ℤ) • (T * G.signOperator B (.ofAdd y)) := by
  refine G.linearMap_ext fun μ m hm => ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    signOperator_apply G B hm, map_zsmul, signOperator_apply G B (hT μ m hm), smul_smul, map_add,
    LinearMap.add_apply, Int.negOnePow_add, Units.val_mul]

/-- An operator that preserves the degrees commutes with the sign operators. -/
theorem commute_signOperator_of_forall_mem {T : Module.End R M}
    (hT : ∀ (μ : X), ∀ m ∈ G.piece μ, T m ∈ G.piece μ) (y : Y) :
    Commute (G.signOperator B (.ofAdd y)) T := by
  simpa [Commute, SemiconjBy] using
    signOperator_mul_of_forall_mem G B (ν := 0) (T := T) (by simpa using hT) y

end TauCeti.InternalGrading
