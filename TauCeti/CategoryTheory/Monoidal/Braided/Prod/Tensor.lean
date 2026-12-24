/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer
public import TauCeti.CategoryTheory.Monoidal.Braided.Prod.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu

/-!
# The tensor product of two braided functors with centralizing images

Let `C` be a braided monoidal category and let `F : C₁ ⥤ C` and `G : C₂ ⥤ C` be lax braided
functors. The functor `(X₁, X₂) ↦ F.obj X₁ ⊗ G.obj X₂` from `C₁ × C₂` is
`F.prod G ⋙ tensor C`, which is lax monoidal by Mathlib (`tensor C` is monoidal through the
interchange `tensorμ`). It need not be braided for the componentwise braiding of `C₁ × C₂`
(`TauCeti.prodBraided`): tensoring is braided only when `C` is symmetric
(`TauCeti.tensorμ_comp_braiding`). This file shows that it is braided as soon as every
`G.obj X₂` centralizes every `F.obj X₁` in the sense of `TauCeti.braidedCentralizer`, that is,
the double braiding of `F.obj X₁` and `G.obj X₂` is the identity.

The key identity is `TauCeti.tensorμ_comp_tensorHom_braiding`: interchanging and then braiding
the two pairs of factors separately is braiding the two tensor products past each other and then
interchanging, provided the outer factors `A` and `B'` of `(A ⊗ B) ⊗ (A' ⊗ B')` centralize each
other. The two sides differ exactly by the double braiding of `A` and `B'`.

## Main declarations

* `TauCeti.tensorμ_comp_tensorHom_braiding`: the interchange commutes with the braidings when the
  outer factors centralize each other;
* `CategoryTheory.Functor.prodTensorLaxBraided` and `CategoryTheory.Functor.prodTensorBraided`:
  the lax braided, respectively braided, structure of `F.prod G ⋙ tensor C` when the images of
  `F` and `G` centralize each other.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal

namespace TauCeti

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- If `B'` centralizes `A`, interchanging `(A ⊗ B) ⊗ (A' ⊗ B')` and then braiding `A` past `A'`
and `B` past `B'` is braiding `A ⊗ B` past `A' ⊗ B'` and then interchanging. -/
@[reassoc]
theorem tensorμ_comp_tensorHom_braiding {A B A' B' : C} (h : braidedCentralizer B' A) :
    tensorμ A B A' B' ≫ ((β_ A A').hom ⊗ₘ (β_ B B').hom) =
      (β_ (A ⊗ B) (A' ⊗ B')).hom ≫ tensorμ A' B' A B := by
  have h' : (β_ B' A).hom = (β_ A B').inv := by
    rw [← cancel_epi (β_ A B').hom, braidedCentralizer_iff.mp h, Iso.hom_inv_id]
  simp [tensorμ, h', tensorHom_def]

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
variable {C₁ C₂ : Type*} [Category C₁] [MonoidalCategory C₁] [BraidedCategory C₁]
  [Category C₂] [MonoidalCategory C₂] [BraidedCategory C₂]

/-- The braiding condition for `F.prod G ⋙ tensor C` when the images of `F` and `G` centralize
each other. -/
theorem μ_prod_comp_tensor_comp_map_braiding (F : C₁ ⥤ C) (G : C₂ ⥤ C) [F.LaxBraided]
    [G.LaxBraided] (h : ∀ X Y, braidedCentralizer (G.obj Y) (F.obj X)) (X Y : C₁ × C₂) :
    μ (F.prod G ⋙ tensor C) X Y ≫ (F.prod G ⋙ tensor C).map (β_ X Y).hom =
      (β_ ((F.prod G ⋙ tensor C).obj X) ((F.prod G ⋙ tensor C).obj Y)).hom ≫
        μ (F.prod G ⋙ tensor C) Y X := by
  simp only [Functor.comp_obj, Functor.comp_map, comp_μ, tensor_μ, Functor.prod_obj,
    Functor.prod_map, tensor_map, Category.assoc, Functor.prod_μ_fst, Functor.prod_μ_snd,
    prodBraided_braiding, Iso.prod_hom, tensor_obj, tensorHom_comp_tensorHom,
    Functor.LaxBraided.braided]
  rw [← tensorHom_comp_tensorHom, tensorμ_comp_tensorHom_braiding_assoc (h X.1 Y.2)]

/-- If every `G.obj Y` centralizes every `F.obj X`, then `(X, Y) ↦ F.obj X ⊗ G.obj Y` is a lax
braided functor from `C₁ × C₂`, with the componentwise braiding. -/
abbrev prodTensorLaxBraided (F : C₁ ⥤ C) (G : C₂ ⥤ C) [F.LaxBraided] [G.LaxBraided]
    (h : ∀ X Y, braidedCentralizer (G.obj Y) (F.obj X)) : (F.prod G ⋙ tensor C).LaxBraided where
  braided := μ_prod_comp_tensor_comp_map_braiding F G h

/-- If every `G.obj Y` centralizes every `F.obj X`, then `(X, Y) ↦ F.obj X ⊗ G.obj Y` is a braided
functor from `C₁ × C₂`, with the componentwise braiding. -/
abbrev prodTensorBraided (F : C₁ ⥤ C) (G : C₂ ⥤ C) [F.Braided] [G.Braided]
    (h : ∀ X Y, braidedCentralizer (G.obj Y) (F.obj X)) : (F.prod G ⋙ tensor C).Braided where
  braided := μ_prod_comp_tensor_comp_map_braiding F G h

end CategoryTheory.Functor
