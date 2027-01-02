/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Small colimits of presentable objects

A colimit of `κ`-presentable objects over a diagram with fewer than `κ` arrows is `κ`-presentable.
Mathlib proves this for locally `w`-small categories
(`CategoryTheory.isCardinalPresentable_of_isColimit`), and for categories in whose morphism universe
`Type v` the limits of the opposite shape exist
(`CategoryTheory.isCardinalPresentable_of_isColimit'`). Neither hypothesis is needed: the second one
holds after lifting the morphisms of the category to a larger universe, which does not change
presentability. Mathlib's `CategoryTheory.isCardinalPresentable_of_isColimit` uses the equivalence
with a category with smaller morphism types in the same way.
-/

public section

universe w v' v u' u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- The point of a colimit cocone over a diagram with fewer than `κ` arrows, all of whose objects
are `κ`-presentable, is `κ`-presentable. For `κ : Cardinal.{w}`, neither the index category nor the
hom-sets of `C` need lie in `Type w`. -/
lemma isCardinalPresentable_of_isColimit_of_hasCardinalLT {K : Type u'} [Category.{v'} K]
    {Y : K ⥤ C} (c : Cocone Y) (hc : IsColimit c) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hK : HasCardinalLT (Arrow K) κ) [∀ k, IsCardinalPresentable (Y.obj k) κ] :
    IsCardinalPresentable c.pt κ := by
  -- After lifting the morphisms of `C` to `Type (max v u')`, limits of shape `Kᵒᵖ` exist there.
  let e : C ≌ ULiftHom.{u'} C := ULiftHom.equiv
  have (k : K) : IsCardinalPresentable ((Y ⋙ e.functor).obj k) κ := by
    dsimp only [Functor.comp_obj]; infer_instance
  rw [← isCardinalPresentable_iff_of_isEquivalence c.pt κ e.functor]
  exact isCardinalPresentable_of_isColimit' _ (isColimitOfPreserves e.functor hc) κ hK

end CategoryTheory
