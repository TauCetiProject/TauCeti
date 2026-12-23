/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
import TauCeti.CategoryTheory.Monoidal.Action.Coherence
import TauCeti.CategoryTheory.Monoidal.Mod.Basic

/-!
# Splitting module maps over a separable algebra

Let `A` be a monoid object in a monoidal category `C`. A *separability section* of `A` is a section
`A ⟶ A ⊗ A` of the multiplication which is a map of `A`-bimodules. Given one, any morphism between
the objects underlying two `A`-modules can be averaged to a morphism of modules, as in the proof of
Maschke's theorem. Averaging fixes morphisms of modules and commutes with composing with them, so a
morphism of modules splits as soon as its underlying morphism does.

Modules are objects of `Mod D A`, for any category `D` on which `C` acts on the left. Following
`TauCeti.CategoryTheory.Monoidal.Mod.OneSided`, right `A`-modules in `C` are objects of
`Mod Cᴹᵒᵖ (mop A)`, and `TauCeti.SeparabilitySection.mop` makes the results apply to them. No
braiding, additivity or existence of limits is assumed.

## Main definitions

* `TauCeti.SeparabilitySection A`: a bimodule section of the multiplication of `A`.
* `TauCeti.SeparabilitySection.mop`: the same section, for `A` in the monoidal opposite.
* `TauCeti.SeparabilitySection.average`: the morphism of modules obtained by averaging a morphism
  of underlying objects.

## Main results

* `TauCeti.SeparabilitySection.isSplitMono_iff` and `TauCeti.SeparabilitySection.isSplitEpi_iff`:
  a morphism of modules is a split monomorphism, or a split epimorphism, if and only if its
  underlying morphism is.
* `TauCeti.SeparabilitySection.splitMonoCategory`: if every monomorphism of `D` splits, then so does
  every monomorphism of `A`-modules in `D`. `TauCeti.SeparabilitySection.splitMonoCategory_rightMod`
  is the case of right `A`-modules in `C`.

## References

* [A. Kirillov Jr., V. Ostrik, *On a q-analogue of the McKay correspondence and the ADE
  classification of sl₂ conformal field theories*](https://arxiv.org/abs/math/0101219),
  Theorem 3.3
* Adapted from Kim Morrison's `FusionImpliesPivotal` formalization (where the averaging and
  splitting results are stated for right modules) and generalized to arbitrary monoidal left
  actions.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalOpposite MonObj
open scoped MonoidalLeftAction

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A section of the multiplication of a monoid object `A` which is a map of `A`-bimodules. An
algebra admitting one is called separable. -/
@[ext]
structure SeparabilitySection (A : C) [MonObj A] where
  /-- The section of the multiplication. -/
  split : A ⟶ A ⊗ A
  /-- It is a section of the multiplication. -/
  split_mul : split ≫ μ[A] = 𝟙 A
  /-- It is a map of left `A`-modules. -/
  mul_split_left : μ[A] ≫ split = A ◁ split ≫ (α_ A A A).inv ≫ μ[A] ▷ A
  /-- It is a map of right `A`-modules. -/
  mul_split_right : μ[A] ≫ split = split ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

namespace SeparabilitySection

attribute [reassoc (attr := simp)] split_mul

variable {A : C} [MonObj A] (s : SeparabilitySection A)

/-- A separability section of `A` is one of `mop A`, with the two sides exchanged. -/
def mop : SeparabilitySection (mop A) where
  split := s.split.mop
  split_mul := Quiver.Hom.unmop_inj s.split_mul
  mul_split_left := Quiver.Hom.unmop_inj s.mul_split_right
  mul_split_right := Quiver.Hom.unmop_inj s.mul_split_left

@[simp]
theorem mop_split : s.mop.split = s.split.mop := (rfl)

/-- The section is determined by its value on the unit, by right linearity. -/
theorem one_split_whiskerRight :
    (λ_ A).inv ≫ (η[A] ≫ s.split) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = s.split := by
  rw [comp_whiskerRight_assoc, ← s.mul_split_right, one_mul_assoc, Iso.inv_hom_id_assoc]

/-- The section is determined by its value on the unit, by left linearity. -/
theorem whiskerLeft_one_split :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ s.split) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = s.split := by
  rw [whiskerLeft_comp_assoc, ← s.mul_split_left, mul_one_assoc, Iso.inv_hom_id_assoc]

variable {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]

section Coact

variable (M : D) [ModObj A M]

/-- The section of the action of `A` on a module `M` given by a separability section: insert the
value of the section on the unit, then act with its second factor. -/
def coact : M ⟶ A ⊙ₗ M :=
  (λₗ M).inv ≫ (η[A] ≫ s.split) ⊵ₗ M ≫ (αₗ A A M).hom ≫ A ⊴ₗ γ[A, M]

theorem coact_def :
    s.coact M = (λₗ M).inv ≫ (η[A] ≫ s.split) ⊵ₗ M ≫ (αₗ A A M).hom ≫ A ⊴ₗ γ[A, M] := (rfl)

/-- `coact` is a section of the action. -/
@[reassoc (attr := simp)]
theorem coact_smul : s.coact M ≫ γ[A, M] = 𝟙 M := by
  simp only [coact_def, Category.assoc]
  rw [← ModObj.mul_smul, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  simp

/-- Acting and then applying `coact` is applying the section to `A` and then acting with its second
factor. -/
@[reassoc]
theorem smul_coact : γ[A, M] ≫ s.coact M =
    s.split ⊵ₗ M ≫ (αₗ A A M).hom ≫ A ⊴ₗ γ[A, M] := by
  conv_rhs => rw [← s.one_split_whiskerRight]
  rw [coact_def, ← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc,
    MonoidalLeftAction.action_exchange_assoc]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.leftUnitor_inv_actionHom,
    MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, ModObj.mul_smul]
  rw [MonoidalLeftAction.actionHomRight_comp _ (αₗ A A M).hom,
    MonoidalLeftAction.associator_actionHom_assoc, Iso.inv_hom_id_assoc]

/-- `coact` is a morphism of modules from `M` to the free module `A ⊙ₗ M`. -/
@[reassoc]
theorem smul_coact_eq_actionHomRight_coact : γ[A, M] ≫ s.coact M =
    A ⊴ₗ s.coact M ≫ (αₗ A A M).inv ≫ μ[A] ⊵ₗ M := by
  have ha : (αₗ A (A ⊗ A) M).inv ≫ (α_ A A A).inv ⊵ₗ M =
      A ⊴ₗ (αₗ A A M).hom ≫ (αₗ A A (A ⊙ₗ M)).inv ≫ (αₗ (A ⊗ A) A M).inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (· ≫ (αₗ (A ⊗ A) A M).inv)
        (MonoidalLeftAction.associator_actionHom_inv_hom A A A M)
  have hx : μ[A] ⊵ₗ (A ⊙ₗ M) ≫ A ⊴ₗ γ[A, M] = (A ⊗ A) ⊴ₗ γ[A, M] ≫ μ[A] ⊵ₗ M :=
    (MonoidalLeftAction.action_exchange _ _).symm
  rw [smul_coact, coact_def]
  conv_lhs => rw [← s.whiskerLeft_one_split]
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, MonoidalLeftAction.rightUnitor_inv_actionHom,
    MonoidalLeftAction.whiskerLeft_actionHomLeft,
    MonoidalLeftAction.whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc, reassoc_of% ha, hx,
    MonoidalLeftAction.tensor_actionHomRight]

variable {M} in
/-- `coact` is natural in morphisms of modules. -/
@[reassoc]
theorem coact_naturality {N : D} [ModObj A N] (g : M ⟶ N) [IsModHom A g] :
    g ≫ s.coact N = s.coact M ≫ A ⊴ₗ g := by
  rw [coact_def, coact_def, ← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc,
    MonoidalLeftAction.action_exchange_assoc]
  simp [← MonoidalLeftAction.actionHomRight_comp]

end Coact

section Average

variable {M N P : Mod D A}

/-- Average a morphism between the objects underlying two modules to a morphism of modules. -/
def average (f : M.X ⟶ N.X) : M ⟶ N :=
  Mod.Hom.mk' (s.coact M.X ≫ A ⊴ₗ f ≫ γ[A, N.X]) (by
    rw [smul_coact_eq_actionHomRight_coact_assoc, ← MonoidalLeftAction.action_exchange_assoc,
      ModObj.mul_smul]
    simp)

@[simp]
theorem average_hom (f : M.X ⟶ N.X) :
    (s.average f).hom = s.coact M.X ≫ A ⊴ₗ f ≫ γ[A, N.X] := (rfl)

/-- Averaging fixes morphisms of modules. -/
-- Fire before underlying-map projections expand.
@[simp↓]
theorem average_hom_eq_self (g : M ⟶ N) : s.average g.hom = g := by
  ext
  rw [average_hom, ← IsModHom.smul_hom, coact_smul_assoc]

/-- Averaging the identity morphism on the underlying object gives the identity module morphism. -/
@[simp]
theorem average_id : s.average (𝟙 M.X) = 𝟙 M :=
  s.average_hom_eq_self (𝟙 M)

/-- Averaging commutes with composing with a morphism of modules on the left. -/
@[reassoc]
theorem comp_average (g : M ⟶ N) (f : N.X ⟶ P.X) :
    g ≫ s.average f = s.average (g.hom ≫ f) := by
  ext
  simp [coact_naturality_assoc]

/-- Averaging commutes with composing with a morphism of modules on the right. -/
@[reassoc]
theorem average_comp (f : M.X ⟶ N.X) (g : N ⟶ P) :
    s.average f ≫ g = s.average (f ≫ g.hom) := by
  ext
  simp

include s

/-- Over a separable algebra, a morphism of modules is a split monomorphism if and only if its
underlying morphism is. -/
theorem isSplitMono_iff (g : M ⟶ N) : IsSplitMono g ↔ IsSplitMono g.hom := by
  refine ⟨fun _ ↦ inferInstanceAs (IsSplitMono ((Mod.forget A).map g)), fun _ ↦ ?_⟩
  refine IsSplitMono.mk' ⟨s.average (retraction g.hom), ?_⟩
  rw [comp_average, IsSplitMono.id, average_id]

/-- Over a separable algebra, a morphism of modules is a split epimorphism if and only if its
underlying morphism is. -/
theorem isSplitEpi_iff (g : M ⟶ N) : IsSplitEpi g ↔ IsSplitEpi g.hom := by
  refine ⟨fun _ ↦ inferInstanceAs (IsSplitEpi ((Mod.forget A).map g)), fun _ ↦ ?_⟩
  refine IsSplitEpi.mk' ⟨s.average (section_ g.hom), ?_⟩
  rw [average_comp, IsSplitEpi.id, average_id]

/-- If every monomorphism of `D` splits, so does every monomorphism of modules in `D` over a
separable algebra. -/
theorem splitMonoCategory [SplitMonoCategory D] : SplitMonoCategory (Mod D A) where
  isSplitMono_of_mono g _ :=
    (s.isSplitMono_iff g).mpr (isSplitMono_of_mono ((Mod.forget A).map g))

end Average

include s

/-- If every monomorphism of `C` splits, so does every monomorphism of right modules over a
separable algebra in `C`. -/
theorem splitMonoCategory_rightMod [SplitMonoCategory C] :
    SplitMonoCategory (Mod Cᴹᵒᵖ (MonoidalOpposite.mop A)) :=
  have := (MonoidalOpposite.mopEquiv C).functor.splitMonoCategoryImpOfIsEquivalence
  s.mop.splitMonoCategory

end SeparabilitySection

end TauCeti
