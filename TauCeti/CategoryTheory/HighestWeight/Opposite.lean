/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Opposite
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor
public import TauCeti.CategoryTheory.HighestWeight.Basic
public import TauCeti.CategoryTheory.Projective.Opposite
public import TauCeti.CategoryTheory.Simple.Opposite

/-!
# The opposite of a highest weight system

A highest weight system `L(λ)`, `Δ(λ)`, `∇(λ)` in an abelian category `C` gives one in `Cᵒᵖ` with
the same labels. Its standard objects are the opposites of the `∇(λ)` and its costandard objects are
the opposites of the `Δ(λ)`. So every statement about standard objects has a dual about costandard
objects.

## Main definitions

* `TauCeti.HighestWeightSystem.op`: the opposite highest weight system.

## Main results

* `TauCeti.HighestWeightSystem.hasLabelsIn_op_iff`: an object of `Cᵒᵖ` has composition factors with
  labels in `S` if and only if the underlying object of `C` does.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace TauCeti.HighestWeightSystem

variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [PartialOrder Λ]
  (H : HighestWeightSystem C Λ) {S : Set Λ}

/-- The opposite highest weight system. It exchanges standard and costandard objects. -/
-- The body is exposed because the types of `H.op.head` and `H.op.socle` depend on it.
@[expose, simps]
noncomputable def op : HighestWeightSystem Cᵒᵖ Λ where
  simple lam := Opposite.op (H.simple lam)
  standard lam := Opposite.op (H.costandard lam)
  costandard lam := Opposite.op (H.standard lam)
  head lam := (H.socle lam).op
  socle lam := (H.head lam).op
  simple_simple _ := inferInstance
  eq_of_iso e := (H.eq_of_iso e.unop).symm
  isEssentialEpi_head lam := isEssentialEpi_op_iff.mpr (H.isEssentialMono_socle lam)
  isEssentialMono_socle lam := isEssentialMono_op_iff.mpr (H.isEssentialEpi_head lam)
  hasFiniteFlag_kernel_head lam := ObjectProperty.prop_of_iso _ (kernelOpOp (H.socle lam)).symm
    (ExactStructure.hasFiniteFlag_abelian_ofObj_op_iff.mpr (H.hasFiniteFlag_cokernel_socle lam))
  hasFiniteFlag_cokernel_socle lam := ObjectProperty.prop_of_iso _ (cokernelOpOp (H.head lam)).symm
    (ExactStructure.hasFiniteFlag_abelian_ofObj_op_iff.mpr (H.hasFiniteFlag_kernel_head lam))

/-- An object of `Cᵒᵖ` has a finite filtration with factors `L(ν)`, `ν ∈ S`, for the opposite
highest weight system if and only if the underlying object of `C` has one for `H`. -/
theorem hasLabelsIn_op_iff {X : Cᵒᵖ} : H.op.HasLabelsIn S X ↔ H.HasLabelsIn S X.unop :=
  -- `H.op.simple ν` is `op (H.simple ν)` by definition of `op`.
  ExactStructure.hasFiniteFlag_abelian_ofObj_op_iff

end TauCeti.HighestWeightSystem
