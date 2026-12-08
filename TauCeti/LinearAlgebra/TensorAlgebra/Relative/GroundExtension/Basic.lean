/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange
public import TauCeti.LinearAlgebra.TensorAlgebra.Relative

/-!
# The relative tensor algebra of scalar-extended generators

The two actions on `K ⊗ V` extend separately to the possibly noncommutative
base `K ⊗ S`. The universal property identifies the resulting relative tensor
algebra with the central extension of the original relative tensor algebra.

## Using the extended actions

Consumers can open `scoped TauCeti.RelativeGroundExtension` for the right action and
activate `TauCeti.CentralBaseChange.module` as a local instance for the left action.
For the regular bimodule `V = S`, use
`attribute [local instance high] TauCeti.CentralBaseChange.module` so tensor notation
selects the transported action consistently with the comparison maps.

## Source

Adapted from the unpublished DGAInfinity §11.1 formalisation by The Tau Ceti
contributors, stage 16 (`16-extended-quadratic-presentation.patch`, Git tree
`48934a6c2c08c688bf40cd4f61901666ab87a326`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.RelativeGroundExtension

universe uk uK uS uV

attribute [local instance low] CentralBaseChange.module

section ExtendedActions

variable (k : Type uk) (K : Type uK) (S : Type uS) (V : Type uV)
  [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring S] [Algebra k S]
  [AddCommMonoid V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "B" => K ⊗[k] S
local notation "M" => K ⊗[k] V

/-- Extend the right action by the scalar extension of the opposite base. -/
scoped instance rightModule : Module Bᵐᵒᵖ M :=
  Module.compHom M (Algebra.TensorProduct.baseChangeOpAlgEquiv k K S).symm.toRingHom

omit [Module S V] [IsScalarTower k S V] [SMulCommClass S Sᵐᵒᵖ V] in
/-- Right multiplication on extended pure tensors extends the original right action. -/
@[simp]
theorem op_tmul_smul_tmul (a b : K) (s : S) (v : V) :
    op (a ⊗ₜ[k] s) • (b ⊗ₜ[k] v) = (a * b) ⊗ₜ[k] (op s • v) := by
  let e := (Algebra.TensorProduct.baseChangeOpAlgEquiv k K S).symm
  calc
    _ = e (op (a ⊗ₜ[k] s)) • (b ⊗ₜ[k] v) :=
      MulAction.compHom_smul_def e.toRingHom.toMonoidHom _ _
    _ = _ := by
      dsimp only [e]
      rw [Algebra.TensorProduct.baseChangeOpAlgEquiv_symm_tmul, CentralBaseChange.tmul_smul_tmul]

/-- Central ground scalars are compatible with the right action. -/
scoped instance rightTower : IsScalarTower K Bᵐᵒᵖ M where
  smul_assoc a b x := by
    let e := (Algebra.TensorProduct.baseChangeOpAlgEquiv k K S).symm
    calc
      (a • b) • x = e (a • b) • x := MulAction.compHom_smul_def e.toRingHom.toMonoidHom _ _
      _ = a • (e b • x) := by rw [map_smul e, smul_assoc]
      _ = a • (b • x) :=
        congrArg (a • ·) (MulAction.compHom_smul_def e.toRingHom.toMonoidHom b x).symm

/-- The two extended actions commute on every scalar-extended generator. -/
scoped instance actionComm : SMulCommClass B Bᵐᵒᵖ M where
  smul_comm l b x := by
    obtain ⟨r, rfl⟩ := op_surjective b
    induction l using TensorProduct.inductionOn with
    | add a b ha hb => simp only [add_smul, smul_add, ha, hb]
    | tmul a s =>
      induction r using TensorProduct.inductionOn with
      | add b c hb hc => simp only [op_add, add_smul, smul_add, hb, hc]
      | tmul b t =>
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => simp only [smul_add, hx, hy]
        | tmul c v => simp [mul_left_comm, smul_comm s (op t)]

end ExtendedActions

variable (k : Type uk) (K : Type uK) (S : Type uS) (V : Type uV)
  [CommRing k] [CommRing K] [Algebra k K] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "B" => K ⊗[k] S
local notation "M" => K ⊗[k] V
local notation "F" => RelativeTensorAlgebra k S V
local notation "C" => K ⊗[k] F

local notation "G" => RelativeTensorAlgebra K B M
local notation "base₀" => RelativeTensorAlgebra.base k S V
local notation "base₁" => RelativeTensorAlgebra.base K B M
local notation "gen₀" => RelativeTensorAlgebra.ι k S V
local notation "gen₁" => RelativeTensorAlgebra.ι K B M

private def extendBase : B →ₐ[K] C :=
  _root_.Algebra.TensorProduct.map (AlgHom.id K K) base₀

private def fromGenerators : G →ₐ[K] C := by
  refine RelativeTensorAlgebra.lift (extendBase k K S V) ((gen₀).baseChange K) ?_ ?_
  · intro a x
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => simp only [add_smul, map_add, add_mul, ha, hb]
    | tmul c s =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [smul_add, map_add, mul_add, hx, hy]
      | tmul d v => simp [extendBase, _root_.Algebra.TensorProduct.tmul_mul_tmul]
  · intro a x
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => simp only [op_add, add_smul, map_add, mul_add, ha, hb]
    | tmul c s =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
      | tmul d v => simp [extendBase, _root_.Algebra.TensorProduct.tmul_mul_tmul, mul_comm c d]

private theorem fromGenerators_base (a : B) :
    fromGenerators k K S V (base₁ a) = extendBase k K S V a := by
  unfold fromGenerators
  apply RelativeTensorAlgebra.lift_base

private theorem fromGenerators_ι (x : M) :
    fromGenerators k K S V (gen₁ x) = (gen₀).baseChange K x := by
  unfold fromGenerators
  apply RelativeTensorAlgebra.lift_ι_apply

/-- Restrict the new tensor algebra along the central ground-ring extension. -/
local instance : Algebra k G := _root_.Algebra.compHom G (algebraMap k K)
local instance : IsScalarTower k K G := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private def intoExtended : F →ₐ[k] G := by
  let j := ((base₁).restrictScalars k).comp _root_.Algebra.TensorProduct.includeRight
  let v := ((gen₁).restrictScalars k).comp (TensorProduct.mk k K V 1)
  refine RelativeTensorAlgebra.lift j v ?_ ?_
  · intro s x
    change gen₁ (1 ⊗ₜ[k] (s • x)) = base₁ (1 ⊗ₜ[k] s) * gen₁ (1 ⊗ₜ[k] x)
    rw [← RelativeTensorAlgebra.ι_smul, CentralBaseChange.tmul_smul_tmul, one_mul]
  · intro s x
    change gen₁ (1 ⊗ₜ[k] (op s • x)) = gen₁ (1 ⊗ₜ[k] x) * base₁ (1 ⊗ₜ[k] s)
    rw [← RelativeTensorAlgebra.ι_op_smul, op_tmul_smul_tmul, one_mul]

private theorem intoExtended_base (s : S) :
    intoExtended k K S V (base₀ s) = base₁ (1 ⊗ₜ[k] s) := by
  unfold intoExtended
  apply RelativeTensorAlgebra.lift_base

private theorem intoExtended_ι (v : V) :
    intoExtended k K S V (gen₀ v) = gen₁ (1 ⊗ₜ[k] v) := by
  unfold intoExtended
  apply RelativeTensorAlgebra.lift_ι_apply

/-- The relative tensor algebra of the extended bimodule over the extended base. -/
def tensorAlgebraEquiv : G ≃ₐ[K] C := by
  let f := fromGenerators k K S V
  let g := AlgHom.liftEquiv k K F G (intoExtended k K S V)
  apply AlgEquiv.ofAlgHom f g
  · apply (AlgHom.liftEquiv k K F C).symm.injective
    apply RelativeTensorAlgebra.hom_ext
    · apply AlgHom.ext
      intro s
      change f (g (1 ⊗ₜ[k] base₀ s)) = _
      simp [f, g, intoExtended_base, fromGenerators_base, extendBase]
    · apply LinearMap.ext
      intro v
      change f (g (1 ⊗ₜ[k] gen₀ v)) = _
      simp [f, g, intoExtended_ι, fromGenerators_ι]
  · apply RelativeTensorAlgebra.hom_ext
    · apply AlgHom.ext
      intro a
      induction a using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul c s =>
        change g (f (base₁ (c ⊗ₜ[k] s))) = _
        simp [f, g, fromGenerators_base, extendBase, intoExtended_base, ← map_smul,
          TensorProduct.smul_tmul']
    · apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c v =>
        change g (f (gen₁ (c ⊗ₜ[k] v))) = _
        simp [f, g, fromGenerators_ι, intoExtended_ι, ← map_smul, TensorProduct.smul_tmul']

/-- The free comparison on a pure tensor of base elements. -/
@[simp]
theorem tensorAlgebraEquiv_base (a : K) (s : S) :
    tensorAlgebraEquiv k K S V (base₁ (a ⊗ₜ[k] s)) = a ⊗ₜ[k] base₀ s := by
  change fromGenerators k K S V _ = _
  rw [fromGenerators_base]
  simp [extendBase]

/-- The free comparison on a pure tensor of generators. -/
@[simp]
theorem tensorAlgebraEquiv_ι (a : K) (v : V) :
    tensorAlgebraEquiv k K S V (gen₁ (a ⊗ₜ[k] v)) = a ⊗ₜ[k] gen₀ v := by
  change fromGenerators k K S V _ = _
  rw [fromGenerators_ι, LinearMap.baseChange_tmul]

end TauCeti.RelativeGroundExtension
