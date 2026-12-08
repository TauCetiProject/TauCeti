/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Pulling back bicategorical operations and extensionality for pseudofunctors

Pointwise heterogeneous extensionality (`CategoryTheory.Pseudofunctor.hext`) compares two
pseudofunctors from their actions on objects, 1-morphisms, 2-morphisms, and comparison
isomorphisms without manually transporting between equal endpoints.

Local preimages through a locally fully faithful pseudofunctor preserve whiskering and
coherence after inserting the pseudofunctor's comparison maps. These formulas supply the
coherence laws for inverse constructions, including when the comparisons reduce to
identities for a strict 2-functor.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Pointwise extensionality for pseudofunctors. Heterogeneous equalities allow the
object, 1-morphism, 2-morphism, and comparison isomorphism data to be compared without
manually transporting between equal endpoints. -/
theorem hext {F G : B ⥤ᵖ C}
    (h_obj : ∀ a, F.obj a = G.obj a)
    (h_map : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h_map₂ : ∀ {a b : B} {f g : a ⟶ b} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α))
    (h_mapId : ∀ a, HEq (F.mapId a) (G.mapId a))
    (h_mapComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  rcases F with ⟨⟨⟨⟨Fo, Fm⟩, F₂⟩, _, _⟩, Fi, Fc, _, _, _, _, _⟩
  rcases G with ⟨⟨⟨⟨Go, Gm⟩, G₂⟩, _, _⟩, Gi, Gc, _, _, _, _, _⟩
  obtain rfl : Fo = Go := funext h_obj
  obtain rfl : @Fm = @Gm :=
    funext fun _ ↦ funext fun _ ↦ funext fun f ↦ eq_of_heq (h_map f)
  obtain rfl : @F₂ = @G₂ :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun α ↦
      eq_of_heq (h_map₂ α)
  obtain rfl : Fi = Gi := funext fun a ↦ eq_of_heq (h_mapId a)
  obtain rfl : @Fc = @Gc :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun f ↦ funext fun g ↦
      eq_of_heq (h_mapComp f g)
  rfl

variable (F : B ⥤ᵖ C) (hF : ∀ a b, (F.mapFunctor a b).FullyFaithful)

/-- Pull back left whiskering with the composition comparisons at its endpoints. -/
theorem preimage_whiskerLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c}
    (α : F.map g ⟶ F.map g') :
    (hF a c).preimage ((F.mapComp f g).hom ≫ F.map f ◁ α ≫ (F.mapComp f g').inv) =
      f ◁ (hF b c).preimage α := by
  have hα : F.map₂ ((hF b c).preimage α) = α := (hF b c).map_preimage α
  calc
    _ = (hF a c).preimage (F.map₂ (f ◁ (hF b c).preimage α)) := by
      congr 1
      rw [F.map₂_whisker_left, hα]
      rfl
    _ = _ := (hF a c).preimage_map _

/-- Pull back right whiskering with the composition comparisons at its endpoints. -/
theorem preimage_whiskerRight {a b c : B} {f f' : a ⟶ b}
    (α : F.map f ⟶ F.map f') (g : b ⟶ c) :
    (hF a c).preimage ((F.mapComp f g).hom ≫ α ▷ F.map g ≫ (F.mapComp f' g).inv) =
      (hF a b).preimage α ▷ g := by
  have hα : F.map₂ ((hF a b).preimage α) = α := (hF a b).map_preimage α
  calc
    _ = (hF a c).preimage (F.map₂ ((hF a b).preimage α ▷ g)) := by
      congr 1
      rw [F.map₂_whisker_right, hα]
      rfl
    _ = _ := (hF a c).preimage_map _

/-- Pull back the left unitor with the identity and composition comparisons. -/
theorem preimage_leftUnitor {a b : B} (f : a ⟶ b) :
    (hF a b).preimage ((F.mapComp (𝟙 a) f).hom ≫
      (F.mapId a).hom ▷ F.map f ≫ (λ_ (F.map f)).hom) = (λ_ f).hom := by
  erw [← F.map₂_left_unitor]
  exact (hF a b).preimage_map _

/-- Pull back the right unitor with the identity and composition comparisons. -/
theorem preimage_rightUnitor {a b : B} (f : a ⟶ b) :
    (hF a b).preimage ((F.mapComp f (𝟙 b)).hom ≫
      F.map f ◁ (F.mapId b).hom ≫ (ρ_ (F.map f)).hom) = (ρ_ f).hom := by
  erw [← F.map₂_right_unitor]
  exact (hF a b).preimage_map _

/-- Pull back the associator with the composition comparisons for both bracketings. -/
theorem preimage_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (hF a d).preimage ((F.mapComp (f ≫ g) h).hom ≫
      (F.mapComp f g).hom ▷ F.map h ≫ (α_ (F.map f) (F.map g) (F.map h)).hom ≫
      F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv) = (α_ f g h).hom := by
  erw [← F.map₂_associator]
  exact (hF a d).preimage_map _

end CategoryTheory.Pseudofunctor
