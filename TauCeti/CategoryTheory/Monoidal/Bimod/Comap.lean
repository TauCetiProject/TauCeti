/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided

/-!
# Restriction of scalars for bimodules

Let `f : P' ⟶ P` and `g : Q' ⟶ Q` be morphisms of monoid objects. A `P`-`Q`-bimodule is then a
`P'`-`Q'`-bimodule on the same object, with the actions precomposed with `f` and `g`. This is the
two-sided version of Mathlib's `CategoryTheory.Mod.comap`, which restricts the left module structure
in `C` and the right module structure in the monoidal opposite of `C`.

## Main declarations

* `Bimod.comap f g : Bimod P Q ⥤ Bimod P' Q'`: restriction of scalars along `f` on the left and
  along `g` on the right.
-/

public section

universe v u

open CategoryTheory MonoidalCategory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P P' Q Q' : Mon C}

/-- Restriction of scalars of bimodules along a morphism `f : P' ⟶ P` of monoid objects on the left
and a morphism `g : Q' ⟶ Q` on the right. The underlying object does not change. -/
@[expose, implicit_reducible, simps obj_X obj_actLeft obj_actRight map_hom]
def comap (f : P'.X ⟶ P.X) [IsMonHom f] (g : Q'.X ⟶ Q.X) [IsMonHom g] :
    Bimod P Q ⥤ Bimod P' Q' where
  -- The module laws are those of Mathlib's `Mod.comap`, for the composite functors below.
  obj M :=
    { X := M.X
      actLeft := f ▷ M.X ≫ M.actLeft
      one_actLeft := by
        simpa [Mod.comap, Mod.scalarRestriction, Bimod.toLeftMod, ofLeftMod] using
          ((Bimod.toLeftMod P Q ⋙ Mod.comap f ⋙ ofLeftMod P').obj M).one_actLeft
      left_assoc := by
        simpa [Mod.comap, Mod.scalarRestriction, Bimod.toLeftMod, ofLeftMod] using
          ((Bimod.toLeftMod P Q ⋙ Mod.comap f ⋙ ofLeftMod P').obj M).left_assoc
      actRight := M.X ◁ g ≫ M.actRight
      actRight_one := by
        simpa [Mod.comap, Mod.scalarRestriction, toRightMod, ofRightMod] using
          ((toRightMod P Q ⋙ Mod.comap g.mop ⋙ ofRightMod Q').obj M).actRight_one
      right_assoc := by
        simpa [Mod.comap, Mod.scalarRestriction, toRightMod, ofRightMod] using
          ((toRightMod P Q ⋙ Mod.comap g.mop ⋙ ofRightMod Q').obj M).right_assoc
      middle_assoc := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← whisker_exchange_assoc, middle_assoc, associator_naturality_left_assoc,
          associator_naturality_right_assoc] }
  map h :=
    { hom := h.hom
      left_act_hom := by
        simpa [Mod.comap, Mod.scalarRestriction, Bimod.toLeftMod, ofLeftMod] using
          ((Bimod.toLeftMod P Q ⋙ Mod.comap f ⋙ ofLeftMod P').map h).left_act_hom
      right_act_hom := by
        simpa [Mod.comap, Mod.scalarRestriction, toRightMod, ofRightMod] using
          ((toRightMod P Q ⋙ Mod.comap g.mop ⋙ ofRightMod Q').map h).right_act_hom }

end Bimod
