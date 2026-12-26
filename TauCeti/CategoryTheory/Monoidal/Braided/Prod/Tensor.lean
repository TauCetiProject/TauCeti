/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

The general identity `TauCeti.tensorμ_comp_tensorHom_braiding` gives the needed interaction
between the interchange and the braidings when the two outer factors centralize each other.

## Main declarations

* `CategoryTheory.Functor.prodTensorLaxBraided` and `CategoryTheory.Functor.prodTensorBraided`:
  the lax braided, respectively braided, structure of `F.prod G ⋙ tensor C` when the images of
  `F` and `G` centralize each other.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal

namespace CategoryTheory.Functor

open TauCeti

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
variable {C₁ C₂ : Type*} [Category C₁] [MonoidalCategory C₁] [BraidedCategory C₁]
  [Category C₂] [MonoidalCategory C₂] [BraidedCategory C₂]

/-- If every `G.obj Y` centralizes every `F.obj X`, then `(X, Y) ↦ F.obj X ⊗ G.obj Y` is a lax
braided functor from `C₁ × C₂`, with the componentwise braiding. -/
abbrev prodTensorLaxBraided (F : C₁ ⥤ C) (G : C₂ ⥤ C) [F.LaxBraided] [G.LaxBraided]
    (h : ∀ X Y, braidedCentralizer (G.obj Y) (F.obj X)) : (F.prod G ⋙ tensor C).LaxBraided where
  braided X Y := by
    simp only [Functor.comp_obj, Functor.comp_map, comp_μ, tensor_μ, Functor.prod_obj,
      Functor.prod_map, tensor_map, Category.assoc, Functor.prod_μ_fst, Functor.prod_μ_snd,
      prodBraided_braiding, Iso.prod_hom, tensor_obj, tensorHom_comp_tensorHom,
      Functor.LaxBraided.braided]
    rw [← tensorHom_comp_tensorHom, tensorμ_comp_tensorHom_braiding_assoc (h X.1 Y.2)]

/-- If every `G.obj Y` centralizes every `F.obj X`, then `(X, Y) ↦ F.obj X ⊗ G.obj Y` is a braided
functor from `C₁ × C₂`, with the componentwise braiding. -/
abbrev prodTensorBraided (F : C₁ ⥤ C) (G : C₂ ⥤ C) [F.Braided] [G.Braided]
    (h : ∀ X Y, braidedCentralizer (G.obj Y) (F.obj X)) : (F.prod G ⋙ tensor C).Braided where
  braided := (prodTensorLaxBraided F G h).braided

end CategoryTheory.Functor
