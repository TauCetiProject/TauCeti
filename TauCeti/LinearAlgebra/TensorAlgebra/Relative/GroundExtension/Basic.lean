/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.CentralBaseChange
public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.Basic

/-!
# The relative tensor algebra of scalar-extended generators

The two actions on `K ⊗[k] V` extend to the possibly noncommutative base `K ⊗[k] S`.
The universal property identifies the resulting relative tensor algebra with the scalar extension
`K ⊗[k] RelativeTensorAlgebra k S V` as `K`-algebras.

## Using the extended actions

Use `open scoped TauCeti.CentralBaseChange` to activate the right action and
register `TauCeti.CentralBaseChange.module` as a local instance for the left action.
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
open scoped TensorProduct TauCeti.CentralBaseChange

namespace TauCeti.RelativeGroundExtension

universe uk uK uS uV

attribute [local instance low] CentralBaseChange.module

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

private theorem fromGenerators_base (a : K) (s : S) :
    fromGenerators k K S V (base₁ (a ⊗ₜ[k] s)) = a ⊗ₜ[k] base₀ s := by
  simp only [fromGenerators, RelativeTensorAlgebra.lift_base, extendBase,
    _root_.Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

private theorem fromGenerators_ι (a : K) (v : V) :
    fromGenerators k K S V (gen₁ (a ⊗ₜ[k] v)) = a ⊗ₜ[k] gen₀ v := by
  simp only [fromGenerators, RelativeTensorAlgebra.lift_ι_apply, LinearMap.baseChange_tmul]

/-- Restrict the new tensor algebra along the ground-ring extension `k → K`. -/
local instance : Algebra k G := _root_.Algebra.compHom G (algebraMap k K)
-- `Algebra.compHom` takes the composite as its algebra map.
local instance : IsScalarTower k K G := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private def intoExtended : F →ₐ[k] G := by
  let j := ((base₁).restrictScalars k).comp _root_.Algebra.TensorProduct.includeRight
  let v := ((gen₁).restrictScalars k).comp (TensorProduct.mk k K V 1)
  refine RelativeTensorAlgebra.lift j v ?_ ?_ <;> intro s x <;>
    simp only [j, v, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      _root_.Algebra.TensorProduct.includeRight_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply]
  · rw [← RelativeTensorAlgebra.ι_smul, CentralBaseChange.tmul_smul_tmul, one_mul]
  · rw [← RelativeTensorAlgebra.ι_op_smul, CentralBaseChange.op_tmul_smul_tmul, one_mul]

private theorem intoExtended_base (s : S) :
    intoExtended k K S V (base₀ s) = base₁ (1 ⊗ₜ[k] s) := by
  simp only [intoExtended, RelativeTensorAlgebra.lift_base, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, _root_.Algebra.TensorProduct.includeRight_apply]

private theorem intoExtended_ι (v : V) :
    intoExtended k K S V (gen₀ v) = gen₁ (1 ⊗ₜ[k] v) := by
  simp only [intoExtended, RelativeTensorAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, TensorProduct.mk_apply]

/-- The relative tensor algebra of `K ⊗[k] V` over `K ⊗[k] S` is equivalent as a `K`-algebra
to the scalar extension `K ⊗[k] RelativeTensorAlgebra k S V`. -/
def tensorAlgebraEquiv : G ≃ₐ[K] C := by
  let f := fromGenerators k K S V
  let g := AlgHom.liftEquiv k K F G (intoExtended k K S V)
  apply AlgEquiv.ofAlgHom f g
  · apply (AlgHom.liftEquiv k K F C).symm.injective
    apply RelativeTensorAlgebra.hom_ext
    · apply AlgHom.ext
      intro s
      simp only [AlgHom.comp_apply, AlgHom.liftEquiv_symm_apply, AlgHom.id_apply, f, g,
        AlgHom.liftEquiv_tmul, one_smul, intoExtended_base, fromGenerators_base]
    · apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.liftEquiv_symm_apply,
        AlgHom.comp_apply, AlgHom.id_apply, f, g, AlgHom.liftEquiv_tmul, one_smul,
        intoExtended_ι, fromGenerators_ι]
  · apply RelativeTensorAlgebra.hom_ext
    · apply AlgHom.ext
      intro a
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      induction a using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul c s =>
        simp only [f, g, fromGenerators_base, AlgHom.liftEquiv_tmul, intoExtended_base,
          ← map_smul, ← TensorProduct.tmul_eq_smul_one_tmul]
    · apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        AlgHom.id_apply]
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c v =>
        simp only [f, g, fromGenerators_ι, AlgHom.liftEquiv_tmul, intoExtended_ι,
          ← map_smul, ← TensorProduct.tmul_eq_smul_one_tmul]

private theorem tensorAlgebraEquiv_apply (x : G) :
    tensorAlgebraEquiv k K S V x = fromGenerators k K S V x := by
  rw [← AlgEquiv.coe_toAlgHom, tensorAlgebraEquiv, AlgEquiv.toAlgHom_ofAlgHom]

/-- The free comparison on a pure tensor of base elements. -/
@[simp]
theorem tensorAlgebraEquiv_base (a : K) (s : S) :
    tensorAlgebraEquiv k K S V (base₁ (a ⊗ₜ[k] s)) = a ⊗ₜ[k] base₀ s := by
  rw [tensorAlgebraEquiv_apply, fromGenerators_base]

/-- The free comparison on a pure tensor of generators. -/
@[simp]
theorem tensorAlgebraEquiv_ι (a : K) (v : V) :
    tensorAlgebraEquiv k K S V (gen₁ (a ⊗ₜ[k] v)) = a ⊗ₜ[k] gen₀ v := by
  rw [tensorAlgebraEquiv_apply, fromGenerators_ι]

/-- The inverse free comparison on a pure tensor of base elements. -/
@[simp]
theorem tensorAlgebraEquiv_symm_tmul_base (a : K) (s : S) :
    (tensorAlgebraEquiv k K S V).symm (a ⊗ₜ[k] base₀ s) = base₁ (a ⊗ₜ[k] s) := by
  rw [← tensorAlgebraEquiv_base, AlgEquiv.symm_apply_apply]

/-- The inverse free comparison on a pure tensor of generators. -/
@[simp]
theorem tensorAlgebraEquiv_symm_tmul_ι (a : K) (v : V) :
    (tensorAlgebraEquiv k K S V).symm (a ⊗ₜ[k] gen₀ v) = gen₁ (a ⊗ₜ[k] v) := by
  rw [← tensorAlgebraEquiv_ι, AlgEquiv.symm_apply_apply]

end TauCeti.RelativeGroundExtension
