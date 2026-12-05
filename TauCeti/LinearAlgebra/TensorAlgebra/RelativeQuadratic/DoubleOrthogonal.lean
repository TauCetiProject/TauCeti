/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Dual.Basic
import TauCeti.LinearAlgebra.Dual.Opposite.Injective
import TauCeti.LinearAlgebra.Exact

/-!
# Mixed double orthogonality for relative quadratic relations

Apply evaluation on the original balanced tensor square to the right orthogonal relation
space. The resulting left annihilator recovers the original relations when the dual factors
represent every right-linear functional and the right dual of the relation quotient separates
points. The latter holds for a projective quotient, in particular over a semisimple right base.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 05 (`05-mixed-double-orthogonality.patch`,
Git tree `7ccad13929f67629b4b46b1d4aab9584addd5a91`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra

open scoped TauCeti.BimoduleRightDual

universe v uS uV

variable (k : Type v) (S : Type uS) (V : Type uV) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "E" => S ⊗[k] Sᵐᵒᵖ
local notation "D" => BimoduleRightDual S
local notation "T" => BalancedTensorProduct k S V V
local notation "U" => BalancedTensorProduct k S (D V) (D V)
local notation "pair" => BimoduleRightDual.tensorBimoduleMap k S V V

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

variable {k S V} (R : Relations k S V)

/-- The relation space with scalars restricted to the right copy of the base ring. -/
def rightRelations : Submodule Sᵐᵒᵖ T := by
  letI : SMul Sᵐᵒᵖ E :=
    (Algebra.TensorProduct.moduleRight (k := k) (A := S) (B := Sᵐᵒᵖ) E).toDistribMulAction.toSMul
  letI : IsScalarTower Sᵐᵒᵖ E T := ⟨fun b a x ↦ by
    rw [Algebra.TensorProduct.smul_moduleRight (k := k) (A := S) E b a,
      smul_eq_mul, mul_smul, TensorProduct.Algebra.smul_def, one_smul]⟩
  exact R.restrictScalars Sᵐᵒᵖ

/-- Restricting the scalar action preserves the elements of the relations. -/
@[simp]
theorem mem_rightRelations_iff (x : T) : x ∈ rightRelations R ↔ x ∈ R := Iff.rfl

/-- A dual tensor is a right relation exactly when its ordered functional factors through
the quotient by the original relations. -/
theorem mem_orthogonal_iff_exists_quotient (z : U) : z ∈ orthogonal R ↔
    ∃ g : D (T ⧸ rightRelations R), g.comp (rightRelations R).mkQ = pair z := by
  let p := rightRelations R
  have hex := Function.Exact.lcomp_of_surjective («T» := S) S
    (LinearMap.exact_subtype_mkQ p) p.mkQ_surjective (pair z)
  simp only [LinearMap.lcomp_apply', Set.mem_range] at hex
  refine Iff.trans ?_ hex
  rw [mem_orthogonal_iff]
  constructor
  · intro h
    exact LinearMap.ext fun x ↦ by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] using
        h x ((mem_rightRelations_iff R x).1 x.property)
  · intro h x hx
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun h (⟨x, (mem_rightRelations_iff R x).2 hx⟩ : p)

variable (k S V)

private theorem pair_smul_tmul (z : U) (s b : S) (x : T) :
    pair z ((s ⊗ₜ[k] op b) • x) = pair (op s • z) x * b := by
  rw [TensorProduct.Algebra.smul_def, smul_comm s (op b), map_smul]
  rw [BimoduleRightDual.tensorBimoduleMap_op_smul_apply]
  rfl

/-- The left annihilator on the original tensor square, evaluated against a subbimodule
of the reversed dual square. -/
def leftOrthogonal (Q : Relations k S (D V)) : Relations k S V where
  carrier := {x | ∀ z ∈ Q, pair z x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy z hz := by rw [map_add, hx z hz, hy z hz, zero_add]
  smul_mem' a x hx z hz := by
    induction a using TensorProduct.inductionOn with
    | tmul s b =>
      have h : op s • z ∈ Q := by
        simpa only [mem_rightRelations_iff] using
          (rightRelations Q).smul_mem (op s) ((mem_rightRelations_iff Q z).2 hz)
      rw [← op_unop b, pair_smul_tmul, hx _ h, zero_mul]
    | add a b ha hb => rw [add_smul, map_add, ha, hb, zero_add]

/-- Membership is vanishing of the right pairing against the entire dual relation space. -/
theorem mem_leftOrthogonal_iff (Q : Relations k S (D V)) (x : T) :
    x ∈ leftOrthogonal k S V Q ↔ ∀ z ∈ Q, pair z x = 0 := Iff.rfl

variable {k S V}

/-- Quotient functionals test the mixed double orthogonal once the ordered pairing
represents every right-linear form. -/
theorem mem_leftOrthogonal_orthogonal_iff (hpair : Function.Surjective pair) (x : T) :
    x ∈ leftOrthogonal k S V (orthogonal R) ↔
      ∀ g : D (T ⧸ rightRelations R), g ((rightRelations R).mkQ x) = 0 := by
  constructor
  · intro hx g
    obtain ⟨z, hz⟩ := hpair (g.comp (rightRelations R).mkQ)
    rw [mem_leftOrthogonal_iff] at hx
    have h := hx z ((mem_orthogonal_iff_exists_quotient R z).2 ⟨g, hz.symm⟩)
    rwa [hz, LinearMap.comp_apply] at h
  · intro h
    rw [mem_leftOrthogonal_iff]
    intro z hz
    obtain ⟨g, hg⟩ := (mem_orthogonal_iff_exists_quotient R z).1 hz
    rw [← hg, LinearMap.comp_apply]
    exact h g

/-- Right relations are recovered by the left annihilator if the dual of their quotient
separates points. -/
theorem leftOrthogonal_orthogonal_of_separates (hpair : Function.Surjective pair)
    (hsep :
      (LinearMap.id : D (T ⧸ rightRelations R) →ₗ[S] D (T ⧸ rightRelations R)).SeparatingRight) :
    leftOrthogonal k S V (orthogonal R) = R := by
  apply le_antisymm
  · intro x hx
    have h := hsep _ ((mem_leftOrthogonal_orthogonal_iff R hpair x).1 hx)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_rightRelations_iff] at h
    exact h
  · intro x hx
    rw [mem_leftOrthogonal_iff]
    exact fun z hz ↦ (mem_orthogonal_iff R z).1 hz x hx

variable [Module.Finite Sᵐᵒᵖ V]

/-- A projective right quotient has separating dual; finite projectivity of the generators
supplies the reversed degree-two equivalence. -/
theorem leftOrthogonal_orthogonal_of_projective [Module.Projective Sᵐᵒᵖ V]
    [Module.Projective Sᵐᵒᵖ (T ⧸ rightRelations R)] :
    leftOrthogonal k S V (orthogonal R) = R := by
  apply leftOrthogonal_orthogonal_of_separates R
  · rw [← BimoduleRightDual.tensorBimoduleEquiv_toLinearMap]
    exact (BimoduleRightDual.tensorBimoduleEquiv k S V V).surjective
  · exact fun m ↦ (TauCeti.forall_unopDual_apply_eq_zero_iff (A := S) m).mp

/-- For finite generators over a right-semisimple base, the mixed double orthogonal recovers
the original relations. -/
theorem leftOrthogonal_orthogonal_of_semisimple [IsSemisimpleRing Sᵐᵒᵖ] :
    leftOrthogonal k S V (orthogonal R) = R := by
  let := Module.projective_of_isSemisimpleRing Sᵐᵒᵖ V
  let := Module.projective_of_isSemisimpleRing Sᵐᵒᵖ (T ⧸ rightRelations R)
  exact leftOrthogonal_orthogonal_of_projective R

end TauCeti.RelativeQuadraticAlgebra
