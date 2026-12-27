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

* `TauCeti.InternalGrading.signOperator_ofAdd`: the operator of `y` is the Koszul twist of the
  grading that is coarsened along `B(-, y)`.
* `LinearMap.IsHomogeneous.signOperator_comp`: the commutation with a homogeneous linear map between
  two graded modules.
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
  rw [signOperatorAux, koszulTwist_one_apply_of_mem _ (mem_coarsen_of_mem G _ hm),
    Int.cast_smul_eq_zsmul, LinearMap.flip_apply]

/-- The sign operators of a module graded by `X`: `y` acts in degree `μ` by
`(-1)^B(μ, y)`. -/
def signOperator : Multiplicative Y →* Module.End R M where
  toFun y := signOperatorAux G B y.toAdd
  map_one' := G.linearMap_ext fun μ m hm => by simp [signOperatorAux_apply G B hm]
  map_mul' y z := G.linearMap_ext fun μ m hm => by
    simp [signOperatorAux_apply G B hm, smul_smul, Int.negOnePow_add, mul_comm]

/-- The sign operator of `y` is the Koszul twist of the coarsening of the grading along
`B(-, y)`. -/
theorem signOperator_ofAdd (y : Y) :
    G.signOperator B (.ofAdd y) = (G.coarsen (B.flip y)).koszulTwist 1 := (rfl)

theorem signOperator_apply_of_mem {μ : X} {m : M} (hm : m ∈ G.piece μ) (y : Y) :
    G.signOperator B (.ofAdd y) m = ((B μ y).negOnePow : ℤ) • m :=
  signOperatorAux_apply G B hm y

/-- The sign operators preserve the degrees. -/
theorem signOperator_mem_piece {μ : X} {m : M} (hm : m ∈ G.piece μ) (y : Y) :
    G.signOperator B (.ofAdd y) m ∈ G.piece μ := by
  rw [signOperator_apply_of_mem G B hm]
  exact zsmul_mem hm _

/-- The sign operators are homogeneous of degree zero. -/
theorem isHomogeneous_signOperator (y : Y) :
    LinearMap.IsHomogeneous (G.signOperator B (.ofAdd y)) G.piece G.piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hm => by
    simpa only [add_zero] using G.signOperator_mem_piece B hm y

/-- The sign operators are involutions. -/
@[simp]
theorem signOperator_mul_self (y : Multiplicative Y) :
    G.signOperator B y * G.signOperator B y = 1 :=
  (G.coarsen (B.flip y.toAdd)).koszulTwist_comp_self 1

/-- The sign operators are involutions, pointwise. -/
@[simp]
theorem signOperator_signOperator (y : Multiplicative Y) (m : M) :
    G.signOperator B y (G.signOperator B y m) = m :=
  (G.coarsen (B.flip y.toAdd)).koszulTwist_koszulTwist 1 m

/-! ### Homogeneous maps -/

section Homogeneous

variable {G} {N : Type*} [AddCommGroup N] [Module R N] {H : InternalGrading R N X}
  {f : M →ₗ[R] N} {ν : X}

/-- Moving a homogeneous map of degree `ν` past the sign operator of `y` gives the sign
`(-1)^B(ν, y)`. -/
theorem _root_.LinearMap.IsHomogeneous.signOperator_apply
    (hf : LinearMap.IsHomogeneous f G.piece H.piece ν) (y : Y) (m : M) :
    H.signOperator B (.ofAdd y) (f m) =
      ((B ν y).negOnePow : ℤ) • f (G.signOperator B (.ofAdd y) m) := by
  have h := (hf.coarsen (B.flip y)).koszulTwist_apply 1 m
  rwa [one_mul, Int.cast_smul_eq_zsmul, LinearMap.flip_apply] at h

/-- A homogeneous map of degree `ν` commutes with the sign operators of `y` up to the sign
`(-1)^B(ν, y)`. -/
theorem _root_.LinearMap.IsHomogeneous.signOperator_comp
    (hf : LinearMap.IsHomogeneous f G.piece H.piece ν) (y : Y) :
    H.signOperator B (.ofAdd y) ∘ₗ f =
      ((B ν y).negOnePow : ℤ) • (f ∘ₗ G.signOperator B (.ofAdd y)) :=
  LinearMap.ext (hf.signOperator_apply B y)

/-- A homogeneous map of degree zero commutes with the sign operators. -/
theorem _root_.LinearMap.IsHomogeneous.signOperator_comp_zero
    (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) (y : Y) :
    H.signOperator B (.ofAdd y) ∘ₗ f = f ∘ₗ G.signOperator B (.ofAdd y) := by
  simpa using hf.signOperator_comp B y

/-- `LinearMap.IsHomogeneous.signOperator_comp` for an endomorphism. -/
theorem _root_.LinearMap.IsHomogeneous.signOperator_mul {T : Module.End R M}
    (hT : LinearMap.IsHomogeneous T G.piece G.piece ν) (y : Y) :
    G.signOperator B (.ofAdd y) * T =
      ((B ν y).negOnePow : ℤ) • (T * G.signOperator B (.ofAdd y)) :=
  hT.signOperator_comp B y

/-- An endomorphism that is homogeneous of degree zero commutes with the sign operators. -/
theorem _root_.LinearMap.IsHomogeneous.commute_signOperator {T : Module.End R M}
    (hT : LinearMap.IsHomogeneous T G.piece G.piece 0) (y : Y) :
    Commute (G.signOperator B (.ofAdd y)) T :=
  hT.signOperator_comp_zero B y

end Homogeneous

end TauCeti.InternalGrading
