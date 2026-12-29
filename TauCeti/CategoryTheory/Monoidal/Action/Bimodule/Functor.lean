/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Bimodule.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.UnitEvaluation

/-!
# Bimodule functors out of the regular bimodule

Let a monoidal category `C` act on a category `M` on both sides, with a bimodule action
`TauCeti.BimoduleAction C C M`. A `TauCeti.BimoduleFunctor C M` is a functor `F : C ⥤ M` from the
regular bimodule (`TauCeti.regularBimoduleAction`) with coherent left lineators
`μₗ F c m : c ⊙ₗ F m ⟶ F (c ⊗ m)` and right lineators `μᵣ F m d : F m ⊙ᵣ d ⟶ F (m ⊗ d)`
(Mathlib's `Functor.LeftLinear` and `Functor.RightLinear`), which commute through the middle
associativity constraints of `C` and of `M`. Its morphisms are the natural transformations
commuting with both families of lineators.

* `TauCeti.BimoduleFunctor.isoMk` builds isomorphisms from natural isomorphisms commuting with the
  lineators.
* `TauCeti.BimoduleFunctor.μₗUnitIso_hom_actionHomLeft_μᵣ` relates the left and right lineators
  at the unit (`Functor.LeftLinear.μₗUnitIso`, `Functor.RightLinear.μᵣUnitIso`) through the
  middle associativity constraint of `M`.

For `M = C` with the regular action these are the bimodule endofunctors of the regular bimodule,
which `TauCeti.BimoduleFunctor.centerEquivalence` identifies with the Drinfeld centre.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS Mathematical Surveys
  and Monographs 205 (2015), Definition 7.1.7 (bimodule categories) and §7.13.

AI assistance: aided by Muse Spark and Codex; Claude also assisted.
-/

public section

universe v₁ v₂ u₁ u₂

namespace TauCeti

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleAction C C M]

/-- A bimodule functor from the regular bimodule `C` to `M`: a functor with coherent left and
right lineators which commute through the middle associativity constraints. -/
structure BimoduleFunctor where
  /-- The underlying functor. -/
  toFunctor : C ⥤ M
  /-- The coherent left lineators. -/
  [leftLinear : toFunctor.LeftLinear C]
  /-- The coherent right lineators. -/
  [rightLinear : toFunctor.RightLinear C]
  /-- The lineators commute through the middle associativity constraints. -/
  mixed (c m d : C) :
    μₗ toFunctor c m ⊵ᵣ d ≫ μᵣ toFunctor (c ⊗ m) d ≫ toFunctor.map (α_ c m d).hom =
      (BimoduleAction.χ c (toFunctor.obj m) d).hom ≫
        c ⊴ₗ μᵣ toFunctor m d ≫ μₗ toFunctor c (m ⊗ d)

attribute [instance] BimoduleFunctor.leftLinear BimoduleFunctor.rightLinear
attribute [reassoc] BimoduleFunctor.mixed

namespace BimoduleFunctor

variable {C M}

/-- A morphism of bimodule functors: a natural transformation commuting with the left and the
right lineators. -/
@[ext]
structure Hom (F G : BimoduleFunctor C M) where
  /-- The underlying natural transformation. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- The natural transformation commutes with the left lineators. -/
  [isLeftLinear : NatTrans.IsLeftLinear hom C]
  /-- The natural transformation commutes with the right lineators. -/
  μᵣ_comp_app (m d : C) :
    μᵣ F.toFunctor m d ≫ hom.app (m ⊗ d) = hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d

attribute [instance] Hom.isLeftLinear
attribute [reassoc (attr := simp)] Hom.μᵣ_comp_app

/-- Bimodule functors form a category, with the identity and the composition of natural
transformations. -/
instance category : Category (BimoduleFunctor C M) where
  Hom := Hom
  id F := { hom := 𝟙 F.toFunctor, μᵣ_comp_app := fun m d ↦ by simp }
  comp τ σ :=
    { hom := τ.hom ≫ σ.hom
      μᵣ_comp_app m d := by simp [τ.μᵣ_comp_app_assoc, σ.μᵣ_comp_app] }

/-- Morphisms of bimodule functors are determined by their underlying natural transformations. -/
@[ext]
theorem hom_ext {F G : BimoduleFunctor C M} {τ σ : F ⟶ G} (h : τ.hom = σ.hom) : τ = σ :=
  Hom.ext h

@[simp] theorem id_hom (F : BimoduleFunctor C M) : Hom.hom (𝟙 F) = 𝟙 F.toFunctor := rfl

@[simp] theorem comp_hom {F G H : BimoduleFunctor C M} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).hom = τ.hom ≫ σ.hom := rfl

/-- An isomorphism of bimodule functors, from a natural isomorphism whose forward map commutes
with the left and the right lineators. -/
def isoMk {F G : BimoduleFunctor C M} (e : F.toFunctor ≅ G.toFunctor)
    [he : NatTrans.IsLeftLinear e.hom C]
    (h : ∀ m d : C, μᵣ F.toFunctor m d ≫ e.hom.app (m ⊗ d) =
      e.hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d) : F ≅ G where
  hom := { hom := e.hom, μᵣ_comp_app := h }
  inv :=
    { hom := e.inv
      μᵣ_comp_app m d := by
        rw [← cancel_epi (e.hom.app m ⊵ᵣ d), ← reassoc_of% (h m d), Iso.hom_inv_id_app]
        simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
          Iso.hom_inv_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
        dsimp only [selfRightAction_actionObj]
        rw [Category.comp_id] }
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

/-- The forward map of `BimoduleFunctor.isoMk e h` is `e.hom`. -/
@[simp]
theorem isoMk_hom_hom {F G : BimoduleFunctor C M} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsLeftLinear e.hom C]
    (h : ∀ m d : C, μᵣ F.toFunctor m d ≫ e.hom.app (m ⊗ d) =
      e.hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d) :
    (isoMk e h).hom.hom = e.hom := (rfl)

/-- The inverse map of `BimoduleFunctor.isoMk e h` is `e.inv`. -/
@[simp]
theorem isoMk_inv_hom {F G : BimoduleFunctor C M} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsLeftLinear e.hom C]
    (h : ∀ m d : C, μᵣ F.toFunctor m d ≫ e.hom.app (m ⊗ d) =
      e.hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d) :
    (isoMk e h).inv.hom = e.inv := (rfl)

/-- The right lineators at the unit are natural in morphisms of bimodule functors. -/
@[reassoc (attr := simp)]
theorem actionHomLeft_app_comp_μᵣUnitIso_hom {F G : BimoduleFunctor C M} (τ : F ⟶ G) (c : C) :
    τ.hom.app (𝟙_ C) ⊵ᵣ c ≫ (μᵣUnitIso G.toFunctor c).hom =
      (μᵣUnitIso F.toFunctor c).hom ≫ τ.hom.app c :=
  Functor.RightLinear.actionHomLeft_app_comp_μᵣUnitIso_hom τ.hom τ.μᵣ_comp_app c

/-- The left and right lineators at the unit commute through the middle associativity
constraint of `M`. -/
@[reassoc]
theorem μₗUnitIso_hom_actionHomLeft_μᵣ (F : BimoduleFunctor C M) (c d : C) :
    (μₗUnitIso F.toFunctor c).hom ⊵ᵣ d ≫ μᵣ F.toFunctor c d =
      (BimoduleAction.χ c (F.toFunctor.obj (𝟙_ C)) d).hom ≫
        c ⊴ₗ (μᵣUnitIso F.toFunctor d).hom ≫ μₗ F.toFunctor c d := by
  rw [μₗUnitIso_hom, μᵣUnitIso_hom]
  dsimp only [selfLeftAction_actionObj, selfRightAction_actionObj]
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, μᵣ_naturality_left]
  simp only [selfRightAction_actionHomLeft]
  rw [← triangle, Functor.map_comp, F.mixed_assoc, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, μₗ_naturality_right]
  simp only [selfLeftAction_actionHomRight]

end BimoduleFunctor

end TauCeti
