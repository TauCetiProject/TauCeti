/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Square
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic

/-!
# Pure and mixed quadratic relations in a tensor product presentation

The pure relations come from the two given quadratic relation bimodules.
The mixed relation is the reverse word minus the crossing parameter times the
forward word. All three families generate a submodule over the full enveloping
algebra of the tensor product base.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct RelativeQuadraticAlgebra

variable {k A B V W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]

local notation "C" => A ⊗[k] B
local notation "G" => GeneratorModule k A B V W
local notation "U" => BalancedTensorProduct k C G G
local notation "D" => fourBlocks k A B V W

variable (R : Relations k A V) (P : Relations k B W) (q : k)

/-- The pure relation families and the mixed crossing family in the balanced generator square. -/
def relationSet : Set U :=
  ((fun z ↦ (D).symm ((z ⊗ₜ[k] (1 : B), 0), (0, 0))) '' (R : Set _)) ∪
    ((fun z ↦ (D).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] z))) '' (P : Set _)) ∪
    Set.range (fun x : V ⊗[k] W ↦ (D).symm ((0, -(q • x)), (x, 0)))

/-- A relation generator comes from one of the two pure families or the mixed crossing graph. -/
theorem mem_relationSet_iff {z : U} :
    z ∈ relationSet R P q ↔
      (∃ x ∈ R, (D).symm ((x ⊗ₜ[k] (1 : B), 0), (0, 0)) = z) ∨
      (∃ x ∈ P, (D).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] x)) = z) ∨
      ∃ x : V ⊗[k] W, (D).symm ((0, -(q • x)), (x, 0)) = z := by
  simp [relationSet, or_assoc]

/-- Quadratic product relations as a subbimodule over the tensor product base. -/
def productRelations : Relations k C G := Submodule.span (C ⊗[k] Cᵐᵒᵖ) (relationSet R P q)

/-- The three families of relation generators span the product relation subbimodule. -/
theorem productRelations_eq_span :
    productRelations R P q = Submodule.span (C ⊗[k] Cᵐᵒᵖ) (relationSet R P q) :=
  (rfl)

/-- The pure left relations belong to the combined relation subbimodule. -/
theorem left_mem_productRelations {z} (hz : z ∈ R) :
    (D).symm ((z ⊗ₜ[k] (1 : B), 0), (0, 0)) ∈ productRelations R P q := by
  rw [productRelations_eq_span]
  exact Submodule.subset_span ((mem_relationSet_iff R P q).2 (.inl ⟨z, hz, rfl⟩))

/-- The pure right relations belong to the combined relation subbimodule. -/
theorem right_mem_productRelations {z} (hz : z ∈ P) :
    (D).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] z)) ∈ productRelations R P q := by
  rw [productRelations_eq_span]
  exact Submodule.subset_span ((mem_relationSet_iff R P q).2 (.inr (.inl ⟨z, hz, rfl⟩)))

/-- Every element of the mixed crossing graph is a product relation. -/
theorem mixed_mem_productRelations (x : V ⊗[k] W) :
    (D).symm ((0, -(q • x)), (x, 0)) ∈ productRelations R P q := by
  rw [productRelations_eq_span]
  exact Submodule.subset_span ((mem_relationSet_iff R P q).2 (.inr (.inr ⟨x, rfl⟩)))

variable {H : Type*} [Ring H] [Algebra k H]

/-- Descent amounts to the two pure tests and a single ordered mixed crossing. -/
theorem eval₂_productRelations_eq_zero_iff (j : (A ⊗[k] B) →ₐ[k] H) (f : G →ₗ[k] H)
    (hl : ∀ (s : C) (x : G), f (s • x) = j s * f x)
    (hr : ∀ (s : C) (x : G), f (op s • x) = f x * j s) :
    (∀ z ∈ productRelations R P q, eval₂ j f hl hr z = 0) ↔
      (∀ z ∈ R, eval₂ j f hl hr ((D).symm ((z ⊗ₜ[k] (1 : B), 0), (0, 0))) = 0) ∧
      (∀ z ∈ P, eval₂ j f hl hr ((D).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] z))) = 0) ∧
      ∀ x : V ⊗[k] W, eval₂ j f hl hr ((D).symm ((0, 0), (x, 0))) =
        q • eval₂ j f hl hr ((D).symm ((0, x), (0, 0))) := by
  rw [productRelations_eq_span, eval₂_span_eq_zero_iff]
  simp only [relationSet, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_range]
  rw [and_assoc]
  apply and_congr_right'
  apply and_congr_right'
  apply forall_congr'
  intro x
  have h : (((0, -(q • x)), (x, 0)) :
      ((BalancedTensorProduct k A V V ⊗[k] B) × (V ⊗[k] W)) ×
        ((V ⊗[k] W) × (A ⊗[k] BalancedTensorProduct k B W W))) =
      ((0, 0), (x, 0)) - q • ((0, x), (0, 0)) := by
    simp
  rw [h, map_sub, map_smul, map_sub, map_smul, sub_eq_zero]

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
