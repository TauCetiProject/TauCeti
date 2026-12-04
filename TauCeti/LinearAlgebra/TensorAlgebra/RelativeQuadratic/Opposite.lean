/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic
import Mathlib.Algebra.Module.Bimodule

/-!
# Opposites of relative quadratic algebras

Reversing the balanced tensor factors transports the relation space to the opposite base.
The quotient of this presentation is the opposite of the original quadratic algebra.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 07 (`07-opposite-and-handedness.patch`,
Git tree `ad7fc35852ca0d6fa68f4434d8340adbded12535`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra

universe v uS uV

variable {k : Type v} {S : Type uS} {V : Type uV} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

local notation "O" => OppositeBimodule k S V
local notation "e" => OppositeBimodule.of k S V
local notation "t" => OppositeBimodule.tensorEquiv k S V V
local notation "T" => BalancedTensorProduct k S V V
local notation "U" => BalancedTensorProduct k Sᵐᵒᵖ O O

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

/-- The relation subbimodule transported by tensor reversal over the opposite base. -/
def oppositeRelations : Relations k Sᵐᵒᵖ O :=
  Subbimodule.mk (R.toAddSubmonoid.comap (t).symm.toLinearMap.toAddMonoidHom)
    (fun b z hz ↦ by
      change (t).symm (b • z) ∈ R
      rw [OppositeBimodule.tensorEquiv_symm_smul]
      exact Subbimodule.smul_mem' R b hz)
    (fun s z hz ↦ by
      change (t).symm (s • z) ∈ R
      rw [OppositeBimodule.tensorEquiv_symm_op_smul]
      exact Subbimodule.smul_mem R s.unop.unop hz)

/-- A tensor is an opposite relation exactly when its reversal belongs to the original space. -/
theorem mem_oppositeRelations_iff (z : U) : z ∈ oppositeRelations R ↔ (t).symm z ∈ R := Iff.rfl

/-- Reversal carries precisely the original relations to opposite relations. -/
@[simp]
theorem tensorEquiv_mem_oppositeRelations_iff (z : T) : t z ∈ oppositeRelations R ↔ z ∈ R := by
  rw [mem_oppositeRelations_iff, LinearEquiv.symm_apply_apply]

local notation "A" => RelativeQuadraticAlgebra R
local notation "Q" => oppositeRelations R
local notation "B" => RelativeQuadraticAlgebra Q

private def toOpposite : B →ₐ[k] Aᵐᵒᵖ := by
  let j := (base R).op
  let f := (opLinearEquiv k).toLinearMap ∘ₗ ι R ∘ₗ (e).symm.toLinearMap
  have hl (s : Sᵐᵒᵖ) (x : O) : f (s • x) = j s * f x := by
    apply unop_injective
    change ι R ((e).symm (s • x)) = ι R ((e).symm x) * base R s.unop
    rw [OppositeBimodule.symm_of_op_smul, ← op_unop s, ι_op_smul, unop_op]
  have hr (s : Sᵐᵒᵖ) (x : O) : f (op s • x) = f x * j s := by
    apply unop_injective
    change ι R ((e).symm (op s • x)) = base R s.unop * ι R ((e).symm x)
    rw [OppositeBimodule.symm_of_opOp_smul, unop_op, ι_smul]
  apply lift Q j f hl hr
  intro z hz
  have he : (opLinearEquiv k).symm.toLinearMap ∘ₗ eval₂ j f hl hr =
      eval₂ (base R) (ι R) (ι_smul R) (ι_op_smul R) ∘ₗ (t).symm.toLinearMap :=
    BalancedTensorProduct.hom_ext fun x y ↦ by simp [f]
  apply unop_injective
  change ((opLinearEquiv k).symm.toLinearMap ∘ₗ eval₂ j f hl hr) z = 0
  rw [he, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact eval₂_eq_zero_of_hom R _ _ _ _ (AlgHom.id k _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    ((mem_oppositeRelations_iff R z).1 hz)

@[local simp]
private theorem toOpposite_base (s : Sᵐᵒᵖ) : toOpposite R (base Q s) = op (base R s.unop) := by
  unfold toOpposite
  apply lift_base

@[local simp]
private theorem toOpposite_ι (x : O) : toOpposite R (ι Q x) = op (ι R ((e).symm x)) := by
  unfold toOpposite
  apply lift_ι

private def fromOriginal : A →ₐ[k] Bᵐᵒᵖ := by
  let j := (base Q).op.comp (AlgEquiv.opOp k S).toAlgHom
  let f := (opLinearEquiv k).toLinearMap ∘ₗ ι Q ∘ₗ (e).toLinearMap
  have hl (s : S) (x : V) : f (s • x) = j s * f x := by
    apply unop_injective
    change ι Q (e (s • x)) = ι Q (e x) * base Q (op s)
    rw [OppositeBimodule.of_smul, ι_op_smul]
  have hr (s : S) (x : V) : f (op s • x) = f x * j s := by
    apply unop_injective
    change ι Q (e (op s • x)) = base Q (op s) * ι Q (e x)
    rw [OppositeBimodule.of_op_smul, ι_smul]
  apply lift R j f hl hr
  intro z hz
  have he : (opLinearEquiv k).symm.toLinearMap ∘ₗ eval₂ j f hl hr =
      eval₂ (base Q) (ι Q) (ι_smul Q) (ι_op_smul Q) ∘ₗ (t).toLinearMap :=
    BalancedTensorProduct.hom_ext fun x y ↦ by simp [f]
  apply unop_injective
  change ((opLinearEquiv k).symm.toLinearMap ∘ₗ eval₂ j f hl hr) z = 0
  rw [he, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact eval₂_eq_zero_of_hom Q _ _ _ _ (AlgHom.id k _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    ((tensorEquiv_mem_oppositeRelations_iff R z).2 hz)

@[local simp]
private theorem fromOriginal_base (s : S) : fromOriginal R (base R s) = op (base Q (op s)) := by
  unfold fromOriginal
  apply lift_base

@[local simp]
private theorem fromOriginal_ι (x : V) : fromOriginal R (ι R x) = op (ι Q (e x)) := by
  unfold fromOriginal
  apply lift_ι

/-- Opposing the generators and reversing the relations presents the opposite algebra. -/
def oppositeEquiv : B ≃ₐ[k] Aᵐᵒᵖ := by
  apply AlgEquiv.ofAlgHom (toOpposite R) (AlgHom.opComm (fromOriginal R))
  · have h : (AlgHom.opComm (toOpposite R)).comp (fromOriginal R) = AlgHom.id k A := by
      apply hom_ext R <;> simp
    ext x
    exact congrArg op (AlgHom.congr_fun h x.unop)
  · apply hom_ext Q <;> simp

/-- The equivalence sends the opposite base to the opposed image of the original base. -/
@[simp]
theorem oppositeEquiv_base (s : Sᵐᵒᵖ) : oppositeEquiv R (base Q s) = op (base R s.unop) :=
  toOpposite_base R s

/-- The equivalence sends each opposite generator to the opposed original generator. -/
@[simp]
theorem oppositeEquiv_ι (x : O) : oppositeEquiv R (ι Q x) = op (ι R ((e).symm x)) :=
  toOpposite_ι R x

end TauCeti.RelativeQuadraticAlgebra
