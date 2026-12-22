/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Grading
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Relations
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Low-degree components of a relative quadratic algebra

The components of lengths zero and one are the images of the base and generator maps.
Multiplication identifies the balanced square modulo the defining relations with the
length-two component. To detect its kernel, act on the first three terms of the truncated
tensor algebra, with the relations imposed in the last term. Applying a product of two
generators to the unit records their ordered tensor class. This works over a noncommutative
base and applies in particular to the right quadratic dual.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra

variable {k S V : Type*} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

local notation "T" => BalancedTensorProduct k S V V
local notation "Q" => RelativeQuadraticAlgebra R
local notation "μ" => eval₂ (base R) (ι R) (ι_smul R) (ι_op_smul R)

section Truncation

local notation "M" => S × V × (T ⧸ leftRelations R)
local notation "j" => (Algebra.lsmul k k M : S →ₐ[k] Module.End k M)

private def prepend : V →ₗ[k] Module.End k M :=
  LinearMap.mk₂ k
    (fun x p ↦ (0, op p.1 • x, Submodule.Quotient.mk (BalancedTensorProduct.tmul k S x p.2.1)))
    (fun x y p ↦ by simp [smul_add, BalancedTensorProduct.add_tmul, Prod.mk_add_mk])
    (fun c x p ↦ by simp [smul_comm (op p.1) c, Prod.smul_mk])
    (fun x p q ↦ by simp [add_smul, BalancedTensorProduct.tmul_add, Prod.mk_add_mk])
    (fun c x p ↦ by simp [smul_assoc, Prod.smul_mk])

private theorem prepend_smul (s : S) (x : V) :
    prepend R (s • x) = j s * prepend R x := by
  apply LinearMap.ext
  intro p
  simp only [prepend, LinearMap.mk₂_apply, mul_apply_eq_comp, Algebra.lsmul_apply,
    Prod.smul_mk, smul_zero, smul_comm s (op p.1), ← Submodule.Quotient.mk_smul,
    BalancedTensorProduct.smul_tmul_left]

private theorem prepend_op_smul (s : S) (x : V) :
    prepend R (op s • x) = prepend R x * j s := by
  apply LinearMap.ext
  intro p
  simp [prepend, BalancedTensorProduct.balance, ← mul_smul, smul_eq_mul]

private theorem eval₂_prepend_apply (z : T) (p : M) :
    eval₂ j (prepend R) (prepend_smul R) (prepend_op_smul R) z p =
      (0, 0, Submodule.Quotient.mk (op p.1 • z)) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y => simp [prepend]
  | ha x y hx hy => simp [hx, hy, smul_add, Prod.mk_add_mk]

private def truncatedAction : Q →ₐ[k] Module.End k M := by
  refine lift R j (prepend R) (prepend_smul R) (prepend_op_smul R) fun z hz ↦ ?_
  apply LinearMap.ext
  intro p
  rw [eval₂_prepend_apply]
  have h : (Submodule.Quotient.mk (op p.1 • z) : T ⧸ leftRelations R) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero, mem_leftRelations_iff]
    simpa only [mem_rightRelations_iff] using
      (rightRelations R).smul_mem (op p.1) ((mem_rightRelations_iff R z).mpr hz)
  rw [h]
  rfl

private theorem truncatedAction_eval₂ (z : T) :
    truncatedAction R (μ z) (1, 0, 0) = (0, 0, Submodule.Quotient.mk z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y => simp [truncatedAction, prepend]
  | ha x y hx hy => simp [hx, hy, Prod.mk_add_mk]

/-- In degree two the ideal imposes exactly the given bimodule of relations. -/
theorem ker_eval₂_base_ι :
    LinearMap.ker μ = (rightRelations R).restrictScalars k := by
  ext z
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
  rw [mem_rightRelations_iff]
  refine ⟨fun hz ↦ ?_, eval₂_base_ι_eq_zero R⟩
  have h := truncatedAction_eval₂ R z
  rw [hz, map_zero, LinearMap.zero_apply] at h
  apply (mem_leftRelations_iff R z).mp
  exact (Submodule.Quotient.mk_eq_zero (leftRelations R)).mp
    (congrArg (fun p : M ↦ p.2.2) h.symm)

end Truncation

-- A candidate containing each homogeneous piece, with no constraint in lengths above two.
private def lowDegreeRange : ℕ → Submodule k Q
  | 0 => LinearMap.range (base R).toLinearMap
  | 1 => LinearMap.range (ι R)
  | 2 => LinearMap.range μ
  | _ => ⊤

private theorem mul_mem_lowDegreeRange {m n : ℕ} {a b : Q}
    (ha : a ∈ lowDegreeRange R m) (hb : b ∈ lowDegreeRange R n) :
    a * b ∈ lowDegreeRange R (m + n) := by
  rcases m with _ | _ | _ | m <;> rcases n with _ | _ | _ | n <;> try exact Submodule.mem_top
  all_goals
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
  · exact ⟨x * y, map_mul (base R) x y⟩
  · exact ⟨x • y, ι_smul R x y⟩
  · refine ⟨(x ⊗ₜ[k] (1 : Sᵐᵒᵖ)) • y, ?_⟩
    simpa only [op_one, map_one, mul_one, AlgHom.toLinearMap_apply] using
      eval₂_smul_tmul (base R) (ι R) (ι_smul R) (ι_op_smul R) x 1 y
  · exact ⟨op y • x, ι_op_smul R y x⟩
  · exact ⟨BalancedTensorProduct.tmul k S x y, eval₂_tmul ..⟩
  · refine ⟨((1 : S) ⊗ₜ[k] op y) • x, ?_⟩
    simpa only [map_one, one_mul, AlgHom.toLinearMap_apply] using
      eval₂_smul_tmul (base R) (ι R) (ι_smul R) (ι_op_smul R) 1 y x

private theorem lengthPiece_le_lowDegreeRange (n : ℕ) :
    lengthPiece R n ≤ lowDegreeRange R n := by
  intro a ha
  rw [mem_lengthPiece] at ha
  induction ha with
  | base s => exact ⟨s, rfl⟩
  | gen v => exact ⟨v, rfl⟩
  | zero n => exact (lowDegreeRange R n).zero_mem
  | add _ _ hx hy => exact (lowDegreeRange R _).add_mem hx hy
  | smul c _ hx => exact (lowDegreeRange R _).smul_mem c hx
  | mul _ _ hx hy => exact mul_mem_lowDegreeRange R hx hy

/-- The length-zero component is the image of the base algebra. -/
theorem range_base : LinearMap.range (base R).toLinearMap = lengthPiece R 0 :=
  le_antisymm (Set.range_subset_iff.mpr (base_mem_lengthPiece_zero R))
    (lengthPiece_le_lowDegreeRange R 0)

/-- The length-one component is the image of the generating bimodule. -/
theorem range_ι : LinearMap.range (ι R) = lengthPiece R 1 :=
  le_antisymm (Set.range_subset_iff.mpr (ι_mem_lengthPiece_one R))
    (lengthPiece_le_lowDegreeRange R 1)

/-- All homogeneous elements of length two come from the balanced tensor square. -/
theorem range_eval₂_base_ι : LinearMap.range μ = lengthPiece R 2 :=
  le_antisymm (Set.range_subset_iff.mpr (eval₂_base_ι_mem_lengthPiece_two R))
    (lengthPiece_le_lowDegreeRange R 2)

/-- Ordered multiplication identifies the balanced square modulo the relation bimodule
with the degree-two component of the relative quadratic algebra. -/
def squareQuotientEquiv :
    (T ⧸ (rightRelations R).restrictScalars k) ≃ₗ[k] lengthPiece R 2 :=
  (Submodule.quotEquivOfEq _ _ (ker_eval₂_base_ι R).symm).trans
    ((μ).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_eval₂_base_ι R)))

/-- On a representative the equivalence is degree-two evaluation. In particular a pure
tensor class maps to the product of the two generators in the given order. -/
@[simp]
theorem squareQuotientEquiv_mk (z : T) :
    (squareQuotientEquiv R (Submodule.Quotient.mk z) : Q) = μ z := by
  rw [squareQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, LinearMap.quotKerEquivRange_apply_mk]

/-- The inverse records the ordered tensor class of a product of generators. -/
@[simp]
theorem squareQuotientEquiv_symm_mul (x y : V) (h : ι R x * ι R y ∈ lengthPiece R 2) :
    (squareQuotientEquiv R).symm ⟨ι R x * ι R y, h⟩ =
      Submodule.Quotient.mk (BalancedTensorProduct.tmul k S x y) := by
  apply (squareQuotientEquiv R).symm_apply_eq.mpr
  exact Subtype.ext (by rw [squareQuotientEquiv_mk, eval₂_tmul])

end TauCeti.RelativeQuadraticAlgebra
