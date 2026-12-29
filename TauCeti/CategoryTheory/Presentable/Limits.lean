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
(`CategoryTheory.isCardinalPresentable_of_isColimit'`). For a `w`-small diagram neither hypothesis
is needed, if one uses the corepresentable functors lifted to a universe containing `w`. The proof
is adapted from that of `CategoryTheory.isCardinalPresentable_of_isColimit'` by Joël Riou.
-/

public section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- The point of a colimit cocone over a `w`-small diagram with fewer than `κ` arrows, all of whose
objects are `κ`-presentable, is `κ`-presentable. The category `C` need not be locally `w`-small. -/
lemma isCardinalPresentable_of_isColimit_of_hasCardinalLT {K : Type w} [Category.{w} K]
    {Y : K ⥤ C} (c : Cocone Y) (hc : IsColimit c) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hK : HasCardinalLT (Arrow K) κ) [∀ k, IsCardinalPresentable (Y.obj k) κ] :
    IsCardinalPresentable c.pt κ := by
  -- `Hom(c.pt, -)`, lifted to a universe containing `w`, is a limit of accessible functors.
  have (k : Kᵒᵖ) : ((Y.op ⋙ uliftCoyoneda.{w}).obj k).IsCardinalAccessible κ := by
    dsimp; infer_instance
  rw [isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{w}]
  exact Functor.isCardinalAccessible_of_isLimit (uliftCoyoneda.{w}.mapCone c.op)
    (isLimitOfPreserves _ hc.op) κ (by simpa using hK)

end CategoryTheory
