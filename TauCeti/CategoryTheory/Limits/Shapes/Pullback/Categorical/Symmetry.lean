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
def swap : CategoricalPullback F G ⥤ CategoricalPullback G F where
  obj x := ⟨x.snd, x.fst, x.iso.symm⟩
  map f := ⟨f.snd, f.fst, f.w'⟩

/-- The swapped object exchanges its two components and inverts its structure isomorphism. -/
@[simp]
theorem swap_obj (x : CategoricalPullback F G) :
    (swap F G).obj x = ⟨x.snd, x.fst, x.iso.symm⟩ :=
  (rfl)

/-- The swapped morphism exchanges its two components. The heterogeneous equality
allows the endpoints to be identified by `swap_obj` while keeping `swap` opaque. -/
theorem swap_map_heq {x y : CategoricalPullback F G} (f : x ⟶ y) :
    HEq ((swap F G).map f)
      (show CategoricalPullback.Hom (F := G) (G := F)
        ⟨x.snd, x.fst, x.iso.symm⟩ ⟨y.snd, y.fst, y.iso.symm⟩ from ⟨f.snd, f.fst, f.w'⟩) :=
  HEq.rfl

/-- Categorical pullbacks are symmetric in the two legs. -/
def swapEquiv : CategoricalPullback F G ≌ CategoricalPullback G F where
  functor := swap F G
  inverse := swap G F
  unitIso := NatIso.ofComponents (fun x ↦ mkIso (Iso.refl _) (Iso.refl _) (by
    -- The first and second projections of the double swap recover those of `x`,
    -- and its structural isomorphism is the double inverse.
    change F.map (𝟙 x.fst) ≫ x.iso.hom = x.iso.hom ≫ G.map (𝟙 x.snd)
    simp)) (fun f ↦ hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents (fun x ↦ mkIso (Iso.refl _) (Iso.refl _) (by
    -- The target double swap has the same projections and structural isomorphism
    -- as `x`, so the compatibility equation is the identity square.
    change G.map (𝟙 x.fst) ≫ x.iso.hom = x.iso.hom ≫ F.map (𝟙 x.snd)
    simp)) (fun f ↦ hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ := hom_ext (Category.id_comp _) (Category.id_comp _)

/-- The forward functor of the swap equivalence swaps the two projections. -/
@[simp]
theorem swapEquiv_functor : (swapEquiv F G).functor = swap F G :=
  (rfl)

/-- The inverse functor of the swap equivalence swaps the projections back. -/
@[simp]
theorem swapEquiv_inverse : (swapEquiv F G).inverse = swap G F :=
  (rfl)

instance isEquivalence_swap : (swap F G).IsEquivalence :=
  (swapEquiv F G).isEquivalence_functor

end CategoryTheory.Limits.CategoricalPullback
