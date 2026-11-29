/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Symmetry of categorical pullbacks

Swapping the entries of a categorical pullback and inverting its structure isomorphism gives
an equivalence with the categorical pullback of the opposite cospan.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  (F : A ⥤ B) (G : C ⥤ B)

/-- Swap the objects and morphisms in a categorical pullback, reversing the structure
isomorphism. -/
-- Exposed to identify this functor with the component of the pseudofunctor-level swap.
@[expose, simps]
def swap : CategoricalPullback F G ⥤ CategoricalPullback G F where
  obj x := ⟨x.snd, x.fst, x.iso.symm⟩
  map f := ⟨f.snd, f.fst, f.w'⟩

/-- Categorical pullbacks are symmetric in the two legs. -/
def swapEquiv : CategoricalPullback F G ≌ CategoricalPullback G F where
  functor := swap F G
  inverse := swap G F
  unitIso := NatIso.ofComponents (fun x ↦ mkIso (Iso.refl _) (Iso.refl _) (by
    change F.map (𝟙 x.fst) ≫ x.iso.hom = x.iso.hom ≫ G.map (𝟙 x.snd)
    simp)) (fun f ↦ hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents (fun x ↦ mkIso (Iso.refl _) (Iso.refl _) (by
    change G.map (𝟙 x.fst) ≫ x.iso.hom = x.iso.hom ≫ F.map (𝟙 x.snd)
    simp)) (fun f ↦ hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ := hom_ext (Category.id_comp _) (Category.id_comp _)

instance isEquivalence_swap : (swap F G).IsEquivalence :=
  (swapEquiv F G).isEquivalence_functor

end CategoryTheory.Limits.CategoricalPullback
