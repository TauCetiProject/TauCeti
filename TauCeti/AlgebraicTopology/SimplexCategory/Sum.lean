/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum

/-!
# Ordinal sum of two nonempty finite ordinals

Restrict the monoidal product of the augmented simplex category to two nonempty inputs.
This gives the binary operation used to express edgewise subdivision recursively.
-/

public section

open CategoryTheory AugmentedSimplexCategory

namespace SimplexCategory

/-- Concatenate two nonempty ordinals, acting on each block by its own simplex map. -/
@[expose]
def ordinalSum : SimplexCategory × SimplexCategory ⥤ SimplexCategory where
  obj X := tensorObjOf X.1 X.2
  map f := tensorHomOf f.1 f.2
  map_id X := tensor_id (WithInitial.of X.1) (WithInitial.of X.2)
  map_comp {X Y Z} f g := (tensorHom_comp_tensorHom
    (x₁ := WithInitial.of X.1) (y₁ := WithInitial.of Y.1) (z₁ := WithInitial.of Z.1)
    (x₂ := WithInitial.of X.2) (y₂ := WithInitial.of Y.2) (z₂ := WithInitial.of Z.2)
    f.1 f.2 g.1 g.2).symm

@[simp]
lemma ordinalSum_obj (X : SimplexCategory × SimplexCategory) :
    ordinalSum.obj X = tensorObjOf X.1 X.2 := rfl

@[simp]
lemma ordinalSum_map {X Y : SimplexCategory × SimplexCategory} (f : X ⟶ Y) :
    ordinalSum.map f = tensorHomOf f.1 f.2 := rfl

end SimplexCategory
