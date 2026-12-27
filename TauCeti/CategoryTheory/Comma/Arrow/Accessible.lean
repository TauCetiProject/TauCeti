/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Limits.Comma

/-!
# Accessible functors to arrow categories

Colimits in an arrow category are detected by the domain and codomain functors together. So a
functor to `Arrow C` is accessible as soon as its composites with these two functors are. No
hypothesis on `C` is needed.
-/

public section

universe w v v' u u'

namespace CategoryTheory

open Limits Arrow

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A cocone in `Arrow C` is a colimit cocone if its images under the domain and the codomain
functor are. -/
private noncomputable def Arrow.leftRightJointlyReflectColimit {J : Type*} [Category* J]
    {F : J ⥤ Arrow C} {c : Cocone F} (hl : IsColimit (leftFunc.mapCocone c))
    (hr : IsColimit (rightFunc.mapCocone c)) : IsColimit c :=
  -- `Arrow C` is by definition `Comma (𝟭 C) (𝟭 C)`, and `leftFunc` and `rightFunc` are its two
  -- projections.
  Comma.fstSndJointlyReflectColimit hl hr

namespace Functor

/-- A functor to `Arrow C` is `κ`-accessible if its composites with the domain and the codomain
functor are `κ`-accessible. -/
theorem isCardinalAccessible_of_comp_leftFunc_of_comp_rightFunc (F : D ⥤ Arrow C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [(F ⋙ leftFunc).IsCardinalAccessible κ] [(F ⋙ rightFunc).IsCardinalAccessible κ] :
    F.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have := (F ⋙ leftFunc).preservesColimitsOfShape_of_isCardinalAccessible κ J
    have := (F ⋙ rightFunc).preservesColimitsOfShape_of_isCardinalAccessible κ J
    -- The image of `F.mapCocone c` under `leftFunc` is `(F ⋙ leftFunc).mapCocone c` by definition,
    -- and likewise for `rightFunc`.
    exact ⟨⟨fun hc ↦ ⟨leftRightJointlyReflectColimit
      (isColimitOfPreserves (F ⋙ leftFunc) hc) (isColimitOfPreserves (F ⋙ rightFunc) hc)⟩⟩⟩

/-- A functor to `Arrow C` is accessible if its composites with the domain and the codomain functor
are accessible. -/
theorem isAccessible_of_comp_leftFunc_of_comp_rightFunc (F : D ⥤ Arrow C)
    [(F ⋙ leftFunc).IsAccessible.{w}]
    [(F ⋙ rightFunc).IsAccessible.{w}] : F.IsAccessible.{w} := by
  obtain ⟨κ, _, _⟩ := IsAccessible.exists_cardinal.{w} (F ⋙ leftFunc)
  obtain ⟨κ', _, _⟩ := IsAccessible.exists_cardinal.{w} (F ⋙ rightFunc)
  have : Fact (κ ⊔ κ').IsRegular := by
    rcases le_total κ κ' with h | h
    · rwa [sup_eq_right.2 h]
    · rwa [sup_eq_left.2 h]
  have := (F ⋙ leftFunc).isCardinalAccessible_of_le (le_sup_left : κ ≤ κ ⊔ κ')
  have := (F ⋙ rightFunc).isCardinalAccessible_of_le (le_sup_right : κ' ≤ κ ⊔ κ')
  have := F.isCardinalAccessible_of_comp_leftFunc_of_comp_rightFunc (κ ⊔ κ')
  exact F.isAccessible_of_isCardinalAccessible (κ ⊔ κ')

end Functor

end CategoryTheory
