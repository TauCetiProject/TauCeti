/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Lifting properties in product categories

A morphism in a product of categories has the left lifting property against another one as soon as
this holds in each component (`CategoryTheory.HasLiftingProperty.prod` for a binary product and
`CategoryTheory.HasLiftingProperty.pi` for a product of a family). The converse fails: if there is
no commutative square between the two morphisms in one component, then there is none in the
product, and the lifting property in the product holds vacuously.
-/

public section

universe w v v' u u'

namespace CategoryTheory.HasLiftingProperty

/-- A morphism of `C × D` lifts against another one if both of its components do. -/
lemma prod {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {A B X Y : C × D}
    (i : A ⟶ B) (p : X ⟶ Y) [HasLiftingProperty i.1 p.1] [HasLiftingProperty i.2 p.2] :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    have sq₁ : CommSq f.1 i.1 p.1 g.1 := sq.map (Prod.fst C D)
    have sq₂ : CommSq f.2 i.2 p.2 g.2 := sq.map (Prod.snd C D)
    exact ⟨⟨{ l := (sq₁.lift, sq₂.lift) }⟩⟩

/-- A morphism of a product of categories lifts against another one if all of its components do. -/
lemma pi {J : Type w} {C : J → Type u} [∀ j, Category.{v} (C j)] {A B X Y : ∀ j, C j}
    (i : A ⟶ B) (p : X ⟶ Y) [∀ j, HasLiftingProperty (i j) (p j)] : HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    have sq' (j : J) : CommSq (f j) (i j) (p j) (g j) := sq.map (Pi.eval C j)
    exact ⟨⟨{ l := fun j ↦ (sq' j).lift }⟩⟩

end CategoryTheory.HasLiftingProperty
