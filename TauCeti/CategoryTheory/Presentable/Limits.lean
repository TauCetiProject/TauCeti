/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.SmallRepresentatives

/-!
# Small colimits of presentable objects

A colimit of `κ`-presentable objects over a diagram with fewer than `κ` arrows is `κ`-presentable.
Mathlib proves this for locally `w`-small categories
(`CategoryTheory.isCardinalPresentable_of_isColimit`), and for categories in whose morphism universe
`Type v` the limits of the opposite shape exist
(`CategoryTheory.isCardinalPresentable_of_isColimit'`). Neither hypothesis is needed: a category
with fewer than `κ` arrows, for `κ : Cardinal.{w}`, is equivalent to one in `Type w`, and one can
use the corepresentable functors lifted to a universe containing `w`. The last step is adapted from
the proof of `CategoryTheory.isCardinalPresentable_of_isColimit'` by Joël Riou.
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
  -- Replace `K` by an equivalent category whose objects and morphisms lie in `Type w`.
  obtain ⟨S, ⟨e⟩⟩ := SmallCategoryCardinalLT.exists_equivalence κ K hK
  let Y' := e.functor ⋙ Y
  -- `Hom(c.pt, -)`, lifted to a universe containing `w`, is a limit of accessible functors.
  have (j : S.categoryFamilyᵒᵖ) :
      ((Y'.op ⋙ uliftCoyoneda.{w}).obj j).IsCardinalAccessible κ := by
    dsimp [Y']; infer_instance
  rw [isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{w}]
  exact Functor.isCardinalAccessible_of_isLimit
    (uliftCoyoneda.{w}.mapCone (c.whisker e.functor).op)
    (isLimitOfPreserves _ (hc.whiskerEquivalence e).op) κ (by simpa using S.hasCardinalLT)

end CategoryTheory
