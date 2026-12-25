/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.External.Basic

/-!
# The generating bimodule of a product of relative quadratic algebras

For generator bimodules `V` over `A` and `W` over `B`, the product has generators in
`(V ⊗ B) × (A ⊗ W)`. A separate carrier gives this pair its external bimodule structure
over `A ⊗ B` while preserving the given actions on each input. For an additive
predicate it suffices to check generators with pure tensors in both coordinates.

## Source

The pure tensor induction principle and the coordinate action formulas are adapted
from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation by The Tau Ceti
contributors, stage 24 (final Git tree `6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

section Ground

variable (k A B V W : Type*) [CommSemiring k]
  [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

local notation "X" => V ⊗[k] B
local notation "Y" => A ⊗[k] W

/-- The generating module of the product, with a coordinate for each family of generators. -/
def GeneratorModule := X × Y

local notation "G" => GeneratorModule k A B V W

instance : AddCommMonoid G := inferInstanceAs (AddCommMonoid (X × Y))

instance : Module k G := inferInstanceAs (Module k (X × Y))

/-- The ground-linear coordinate equivalence of the product generating bimodule. -/
def generatorEquiv : G ≃ₗ[k] X × Y := LinearEquiv.refl k _

/-- Assemble the left and right generator coordinates. -/
def GeneratorModule.mk (x : X) (y : Y) : G := (generatorEquiv k A B V W).symm (x, y)

@[simp] theorem generatorEquiv_mk (x : X) (y : Y) :
    generatorEquiv k A B V W (GeneratorModule.mk k A B V W x y) = (x, y) :=
  (generatorEquiv k A B V W).apply_symm_apply _

@[simp] theorem generatorEquiv_symm_apply_mk (x : X) (y : Y) :
    (generatorEquiv k A B V W).symm (x, y) = GeneratorModule.mk k A B V W x y := (rfl)

/-- Two linear maps from the generating module agree if they agree on the pure tensors in
each coordinate. -/
@[ext (iff := false) high]
theorem GeneratorModule.linearMap_ext {H : Type*} [AddCommMonoid H] [Module k H]
    {f g : G →ₗ[k] H}
    (hl : ∀ v b, f (GeneratorModule.mk k A B V W (v ⊗ₜ[k] b) 0) =
      g (GeneratorModule.mk k A B V W (v ⊗ₜ[k] b) 0))
    (hr : ∀ a w, f (GeneratorModule.mk k A B V W 0 (a ⊗ₜ[k] w)) =
      g (GeneratorModule.mk k A B V W 0 (a ⊗ₜ[k] w))) : f = g := by
  apply (LinearMap.cancel_right (generatorEquiv k A B V W).symm.surjective).mp
  apply LinearMap.prod_ext
  · apply TensorProduct.ext'
    intro v b
    simpa only [LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_toLinearMap,
      generatorEquiv_symm_apply_mk] using hl v b
  · apply TensorProduct.ext'
    intro a w
    simpa only [LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_toLinearMap,
      generatorEquiv_symm_apply_mk] using hr a w

/-- Two generators agree when their coordinates agree. -/
@[ext] theorem GeneratorModule.ext {g h : G}
    (he : generatorEquiv k A B V W g = generatorEquiv k A B V W h) : g = h :=
  (generatorEquiv k A B V W).injective he

/-- Eliminate a generator by passing to its two coordinates. -/
@[elab_as_elim] theorem GeneratorModule.inductionOn {p : G → Prop} (g : G)
    (h : ∀ x y, p (GeneratorModule.mk k A B V W x y)) : p g := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (generatorEquiv k A B V W).symm.surjective g
  exact h x y

@[simp] theorem GeneratorModule.mk_zero_zero : GeneratorModule.mk k A B V W 0 0 = 0 :=
  (generatorEquiv k A B V W).symm.map_zero

@[simp] theorem GeneratorModule.mk_add_mk (x : X) (y : Y) (x' : X) (y' : Y) :
    GeneratorModule.mk k A B V W x y + GeneratorModule.mk k A B V W x' y' =
      GeneratorModule.mk k A B V W (x + x') (y + y') :=
  ((generatorEquiv k A B V W).symm.map_add _ _).symm

@[simp] theorem GeneratorModule.smul_mk (r : k) (x : X) (y : Y) :
    r • GeneratorModule.mk k A B V W x y = GeneratorModule.mk k A B V W (r • x) (r • y) :=
  ((generatorEquiv k A B V W).symm.map_smul r (x, y)).symm

variable {k A B V W}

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

end Ground

instance (k A B V W : Type*) [CommSemiring k]
    [AddCommGroup A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommGroup V] [Module k V] [AddCommMonoid W] [Module k W] :
    AddCommGroup (GeneratorModule k A B V W) :=
  inferInstanceAs (AddCommGroup ((V ⊗[k] B) × (A ⊗[k] W)))

section Actions

open scoped TauCeti.Algebra.TensorProduct.External

variable (k A B V W : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

local notation "G" => GeneratorModule k A B V W
local notation "C" => A ⊗[k] B
local notation "P" => (V ⊗[k] B) × (A ⊗[k] W)
local notation "mkG" => GeneratorModule.mk k A B V W

section Left

variable [Module A V] [IsScalarTower k A V] [Module B W] [IsScalarTower k B W]

/-- The tensor product of the base algebras acts on both coordinates from the left. -/
@[no_expose] instance : Module C G := inferInstanceAs (Module C P)

instance : IsScalarTower k C G := inferInstanceAs (IsScalarTower k C P)

/-- Taking coordinates intertwines the left action with the external action on each tensor. -/
@[simp] theorem generatorEquiv_smul (c : C) (g : G) :
    generatorEquiv k A B V W (c • g) = c • generatorEquiv k A B V W g := (rfl)

variable {k A B V W}

/-- Left scalar multiplication acts separately on the two generator coordinates. -/
@[simp]
theorem GeneratorModule.left_smul_mk (c : C) (x : V ⊗[k] B) (y : A ⊗[k] W) :
    c • mkG x y = mkG (c • x) (c • y) := by
  apply (generatorEquiv k A B V W).injective
  simp

end Left

section Right

variable [Module Aᵐᵒᵖ V] [IsScalarTower k Aᵐᵒᵖ V] [Module Bᵐᵒᵖ W] [IsScalarTower k Bᵐᵒᵖ W]

/-- The tensor product of the base algebras acts on both coordinates from the right. -/
@[no_expose] instance : Module Cᵐᵒᵖ G := inferInstanceAs (Module Cᵐᵒᵖ P)

instance : IsScalarTower k Cᵐᵒᵖ G := inferInstanceAs (IsScalarTower k Cᵐᵒᵖ P)

/-- Taking coordinates intertwines the right action with the external action on each tensor. -/
@[simp] theorem generatorEquiv_op_smul (c : Cᵐᵒᵖ) (g : G) :
    generatorEquiv k A B V W (c • g) = c • generatorEquiv k A B V W g := (rfl)

variable {k A B V W}

/-- Right scalar multiplication acts separately on the two generator coordinates. -/
@[simp]
theorem GeneratorModule.right_smul_mk (c : Cᵐᵒᵖ) (x : V ⊗[k] B) (y : A ⊗[k] W) :
    c • mkG x y = mkG (c • x) (c • y) := by
  apply (generatorEquiv k A B V W).injective
  simp

end Right

variable [Module A V] [IsScalarTower k A V] [Module B W] [IsScalarTower k B W]
  [Module Aᵐᵒᵖ V] [IsScalarTower k Aᵐᵒᵖ V] [Module Bᵐᵒᵖ W] [IsScalarTower k Bᵐᵒᵖ W]
  [SMulCommClass A Aᵐᵒᵖ V] [SMulCommClass B Bᵐᵒᵖ W]

instance : SMulCommClass C Cᵐᵒᵖ G := inferInstanceAs (SMulCommClass C Cᵐᵒᵖ P)

end Actions

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
