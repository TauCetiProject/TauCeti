/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction

/-!
# Actions by braided functors

Let a monoidal category `S` act on a braided category `C` by monoidal functors. The action is
*braided* if each functor `X ↦ s ⊙ₗ X` preserves the braiding of `C`. For `S = Discrete G` this is
an action of the group `G` by braided autoequivalences.

## Main definitions

* `TauCeti.TensorAction.IsBraided`: the action functors preserve the braiding.
* `TauCeti.TensorAction.instBraidedActionLeft`: the functors of a braided action are braided.

## References

* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*, Selecta
  Mathematica 16 (2010), §4.2.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

namespace TensorAction

/-- **A braided action** of a monoidal category `S` on a braided category `C`: each functor
`X ↦ s ⊙ₗ X` of the action by monoidal functors preserves the braiding of `C`. This is a property of
the action, because the tensor comparisons are part of `TensorAction`. -/
class IsBraided (S C : Type*) [Category* S] [MonoidalCategory S] [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalLeftAction S C] [TensorAction S C] :
    Prop where
  /-- The tensor comparisons carry the action on the braiding to the braiding. -/
  actionHomRight_braiding_hom (s : S) (X Y : C) :
    s ⊴ₗ (β_ X Y).hom ≫ (actionTensorObjIso s Y X).hom =
      (actionTensorObjIso s X Y).hom ≫ (β_ (s ⊙ₗ X) (s ⊙ₗ Y)).hom

variable {S C : Type*} [Category* S] [MonoidalCategory S] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalLeftAction S C] [TensorAction S C] [IsBraided S C]

/-- The tensor comparisons of a braided action carry the action on the braiding to the braiding. -/
@[reassoc]
theorem actionHomRight_braiding_hom (s : S) (X Y : C) :
    s ⊴ₗ (β_ X Y).hom ≫ (actionTensorObjIso s Y X).hom =
      (actionTensorObjIso s X Y).hom ≫ (β_ (s ⊙ₗ X) (s ⊙ₗ Y)).hom :=
  IsBraided.actionHomRight_braiding_hom s X Y

/-- The functors of a braided action are braided. -/
instance instBraidedActionLeft (s : S) : (actionLeft C s).Braided where
  braided X Y := by
    -- `(actionLeft C s).map f` is `s ⊴ₗ f` by definition.
    have h : (actionTensorObjIso s X Y).inv ≫ s ⊴ₗ (β_ X Y).hom =
        (β_ (s ⊙ₗ X) (s ⊙ₗ Y)).hom ≫ (actionTensorObjIso s Y X).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact actionHomRight_braiding_hom s X Y
    rwa [actionTensorObjIso_inv, actionTensorObjIso_inv] at h

end TensorAction

end TauCeti
