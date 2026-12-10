/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Reflecting specified adjunction data

A locally faithful pseudofunctor reflects the triangle identities for a proposed unit and
counit, provided their images are the unit and counit of an adjunction. Fullness is unnecessary
when these lifts are supplied. This applies to forgetful projections from structured
bicategories whose 2-cells carry additional compatibility laws.

The construction uses Mathlib's pseudofunctor coherence and adjunction APIs.
-/

public section

universe u₁ u₂ v₁ v₂ w₁ w₂

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (P : Pseudofunctor B C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Reflect an adjunction along a locally faithful pseudofunctor when lifts of its unit and
counit are given. The comparison isomorphisms account for preservation of identities and
composition up to isomorphism. -/
def adjunctionOfMap [(P.mapFunctor a b).Faithful]
    [(P.mapFunctor b a).Faithful]
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (adj : Adjunction (P.map f) (P.map g))
    (hη : P.map₂ η = (P.mapId a).hom ≫ adj.unit ≫ (P.mapComp f g).inv)
    (hε : P.map₂ ε = (P.mapComp g f).hom ≫ adj.counit ≫ (P.mapId b).inv) :
    Adjunction f g where
  unit := η
  counit := ε
  left_triangle := by
    apply (P.mapFunctor a b).map_injective
    dsimp only [PrelaxFunctor.mapFunctor]
    simp [leftZigzag, bicategoricalComp, hη, hε, P.map₂_iso_inv,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    simpa [leftZigzag, bicategoricalComp, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc] using congrArg
      (fun θ ↦ (P.mapComp (𝟙 a) f).hom ≫ (P.mapId a).hom ▷ P.map f ≫ θ ≫
        P.map f ◁ (P.mapId b).inv ≫ (P.mapComp f (𝟙 b)).inv) adj.left_triangle
  right_triangle := by
    apply (P.mapFunctor b a).map_injective
    dsimp only [PrelaxFunctor.mapFunctor]
    simp [rightZigzag, bicategoricalComp, hη, hε, P.map₂_iso_inv,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    simpa [rightZigzag, bicategoricalComp, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc] using congrArg
      (fun θ ↦ (P.mapComp g (𝟙 a)).hom ≫ P.map g ◁ (P.mapId a).hom ≫ θ ≫
        (P.mapId b).inv ▷ P.map g ≫ (P.mapComp (𝟙 b) g).inv) adj.right_triangle

@[simp]
theorem adjunctionOfMap_unit [(P.mapFunctor a b).Faithful]
    [(P.mapFunctor b a).Faithful]
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (adj : Adjunction (P.map f) (P.map g))
    (hη : P.map₂ η = (P.mapId a).hom ≫ adj.unit ≫ (P.mapComp f g).inv)
    (hε : P.map₂ ε = (P.mapComp g f).hom ≫ adj.counit ≫ (P.mapId b).inv) :
    (P.adjunctionOfMap η ε adj hη hε).unit = η := (rfl)

@[simp]
theorem adjunctionOfMap_counit [(P.mapFunctor a b).Faithful]
    [(P.mapFunctor b a).Faithful]
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (adj : Adjunction (P.map f) (P.map g))
    (hη : P.map₂ η = (P.mapId a).hom ≫ adj.unit ≫ (P.mapComp f g).inv)
    (hε : P.map₂ ε = (P.mapComp g f).hom ≫ adj.counit ≫ (P.mapId b).inv) :
    (P.adjunctionOfMap η ε adj hη hε).counit = ε := (rfl)

/-- Mapping the reflected adjunction recovers the specified target adjunction. -/
@[simp]
theorem mapAdjunction_adjunctionOfMap [(P.mapFunctor a b).Faithful]
    [(P.mapFunctor b a).Faithful]
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (adj : Adjunction (P.map f) (P.map g))
    (hη : P.map₂ η = (P.mapId a).hom ≫ adj.unit ≫ (P.mapComp f g).inv)
    (hε : P.map₂ ε = (P.mapComp g f).hom ≫ adj.counit ≫ (P.mapId b).inv) :
    P.mapAdjunction (P.adjunctionOfMap η ε adj hη hε) = adj := by
  ext <;> simp [hη, hε]

end CategoryTheory.Pseudofunctor
