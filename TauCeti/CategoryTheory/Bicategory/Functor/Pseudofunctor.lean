/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Pseudofunctor comparisons and locally fully faithful pullbacks

The composition comparison is natural in the pair of composable 1-morphisms. We bundle
it as a natural isomorphism between composing then applying a hom-functor and applying
the two hom-functors then composing.

Local preimages preserve whiskering and coherence after inserting the pseudofunctor's
comparison maps. These formulas supply the coherence laws for inverse constructions,
including when the comparisons reduce to identities for a strict 2-functor.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C)

/-- The composition comparison is natural jointly in its two arguments. -/
-- The exported rfl component lemmas require this definition to be exposed.
@[expose, simps! hom_app inv_app]
def mapCompNatIso (a b c : B) :
    Functor.uncurry.obj (precomposing a b c) ⋙ F.mapFunctor a c ≅
      (F.mapFunctor a b).prod (F.mapFunctor b c) ⋙
        Functor.uncurry.obj (precomposing (F.obj a) (F.obj b) (F.obj c)) :=
  NatIso.ofComponents (fun x => F.mapComp x.1 x.2) (by
    intro X Y η
    -- Uncurrying is horizontal composition; the hom-functor acts by F.map₂.
    -- Expose these maps before applying the pseudofunctor whiskering equations.
    change F.map₂ (η.1 ▷ X.2 ≫ Y.1 ◁ η.2) ≫ (F.mapComp Y.1 Y.2).hom =
      (F.mapComp X.1 X.2).hom ≫ (F.map₂ η.1 ▷ F.map X.2 ≫ F.map Y.1 ◁ F.map₂ η.2)
    rw [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id])

variable (hF : ∀ a b, (F.mapFunctor a b).FullyFaithful)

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
