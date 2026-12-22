/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Colimits along a natural epimorphism

Let `s` be a colimit cocone over a functor `P : J ⥤ C` and `σ : P ⟶ G` a natural transformation
whose components are epimorphisms. Suppose that each leg `s.ι.app j` factors through `σ.app j`, as
`σ.app j ≫ f j`. Then the maps `f j` form a cocone over `G` with the same vertex, and this cocone
is a colimit (`CategoryTheory.Limits.IsColimit.ofEpiFac`): the factorizations say that the
kernel of each `σ.app j` dies in the colimit, so passing from `P` to its quotient `G` does not
change the colimit.

## Main definitions

* `CategoryTheory.Limits.Cocone.ofEpiFac`: the cocone over `G` formed by the factorizations.
* `CategoryTheory.Limits.IsColimit.ofEpiFac`: it is a colimit.
-/

public section

namespace CategoryTheory.Limits

variable {J C : Type*} [Category* J] [Category* C] {P G : J ⥤ C} {s : Cocone P}

/-- The cocone over `G` with the vertex of a cocone `s` over `P` and the legs `f j`, when
`σ : P ⟶ G` has epimorphic components and `σ.app j ≫ f j` is the leg of `s` at `j`. -/
@[expose, simps]
def Cocone.ofEpiFac (σ : P ⟶ G) (hσ : ∀ j, Epi (σ.app j)) (f : ∀ j, G.obj j ⟶ s.pt)
    (hf : ∀ j, σ.app j ≫ f j = s.ι.app j) : Cocone G where
  pt := s.pt
  ι :=
    { app := f
      naturality j j' g := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        rw [← cancel_epi (σ.app j), ← NatTrans.naturality_assoc, hf, hf, Cocone.w] }
  -- `hσ` is used through `cancel_epi`.

/-- **A colimit along a natural epimorphism.** If `s` is a colimit cocone over `P`, `σ : P ⟶ G`
has epimorphic components and each leg of `s` factors as `σ.app j ≫ f j`, then the cocone over
`G` with legs `f j` is a colimit. -/
def IsColimit.ofEpiFac (σ : P ⟶ G) (hσ : ∀ j, Epi (σ.app j)) (f : ∀ j, G.obj j ⟶ s.pt)
    (hf : ∀ j, σ.app j ≫ f j = s.ι.app j) (hs : IsColimit s) :
    IsColimit (Cocone.ofEpiFac σ hσ f hf) where
  desc t := hs.desc ((Cocone.precompose σ).obj t)
  fac t j := by
    rw [← cancel_epi (σ.app j)]
    -- The vertex of `Cocone.ofEpiFac` is `s.pt` only after unfolding, so state the goal there.
    change σ.app j ≫ f j ≫ hs.desc _ = _
    simp [reassoc_of% hf]
  uniq t (m : s.pt ⟶ t.pt) hm := hs.uniq ((Cocone.precompose σ).obj t) m fun j ↦ by
    rw [← hf, Category.assoc]
    exact σ.app j ≫= hm j

end CategoryTheory.Limits
