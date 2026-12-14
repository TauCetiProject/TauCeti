/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Generators

/-!
# Pure tensor coordinates of product generators

For an additive predicate on the product generating module, it suffices to treat
generators with a pure tensor in each coordinate. These generators are stable
under both actions of elementary tensors in the product base.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 24 (final Git tree
`6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

section Induction

variable {k A B V W : Type*} [CommSemiring k]
  [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

local notation "G" => GeneratorModule k A B V W
local notation "mkG" => GeneratorModule.mk k A B V W

/-- Induct on a product generator by addition and pairs of pure tensors. -/
@[elab_as_elim]
theorem GeneratorModule.inductionOn_tmul {p : G → Prop} (z : G)
    (ht : ∀ (v : V) (b : B) (a : A) (w : W), p (mkG (v ⊗ₜ[k] b) (a ⊗ₜ[k] w)))
    (ha : ∀ x y, p x → p y → p (x + y)) : p z := by
  induction z using GeneratorModule.inductionOn with
  | h x y =>
    have hx : p (mkG x 0) := by
      induction x using TensorProduct.inductionOn with
      | tmul v b => simpa using ht v b 0 0
      | add x y h₁ h₂ => simpa using ha _ _ h₁ h₂
    have hy : p (mkG 0 y) := by
      induction y using TensorProduct.inductionOn with
      | tmul a w => simpa using ht 0 0 a w
      | add x y h₁ h₂ => simpa using ha _ _ h₁ h₂
    simpa using ha _ _ hx hy

end Induction

variable {k A B V W : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

local notation "mkG" => GeneratorModule.mk k A B V W

open scoped TauCeti.Algebra.TensorProduct.External

/-- Left scalar multiplication acts separately on the two generator coordinates. -/
@[simp]
theorem GeneratorModule.left_smul_mk [Module A V] [Module B W]
    [IsScalarTower k A V] [IsScalarTower k B W]
    (c : A ⊗[k] B) (x : V ⊗[k] B) (y : A ⊗[k] W) :
    c • mkG x y = mkG (c • x) (c • y) := by
  apply (generatorEquiv k A B V W).injective
  simp

/-- Right scalar multiplication acts separately on the two generator coordinates. -/
@[simp]
theorem GeneratorModule.right_smul_mk [Module Aᵐᵒᵖ V] [Module Bᵐᵒᵖ W]
    [IsScalarTower k Aᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ W]
    (c : (A ⊗[k] B)ᵐᵒᵖ) (x : V ⊗[k] B) (y : A ⊗[k] W) :
    c • mkG x y = mkG (c • x) (c • y) := by
  apply (generatorEquiv k A B V W).injective
  simp

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
