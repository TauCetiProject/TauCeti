/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Whiskering
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.BotOrdinal

/-!
# Ordinal formulas for mixed right whiskering

Right whiskering acts on the ordinal of a cell by adding a fixed block on the
left. When the whiskering path ends in `f`, freely adjoin a bottom vertex after
adding the block; when it starts in `g`, first forget bottom preservation.
Together with positive right whiskering, the three formulas here cover every
right whiskering of a cell whose paths start at `plus`. The empty negative
whiskering path is governed by the right unitor.

The positive endopath parameter is arbitrary, including the empty path. Thus
these are formulas for arbitrary cells and arbitrary alternating blocks, not
only the generating unit and counit. Boundary equalities are kept explicit.
These formulas describe the right action in the horizontal composition
functors between the simplex models of the hom-categories.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum tensor product in Mathlib and the existing
finite-ordinal interpretation of the generating adjunction.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory
open TauCeti.SimplexCategory

/-- A positive endopath followed by `f` acts by left ordinal sum and then freely
adjoining a bottom vertex, on both objects and maps. -/
theorem ordinalInterpretation_map_comp_f_eq (r : plus ⟶ plus) :
    (ordinalInterpretation.map (r ≫ f)).toFunctor =
      tensorLeft (plusOrdinal.obj r) ⋙ adjoinBot := by
  rw [ordinalInterpretation.map_comp, ordinalInterpretation_map_f]
  -- Cat composition uses the underlying functor composition.
  erw [Cat.Hom.comp_toFunctor, ordinalInterpretation_map_eq_tensorLeft]
  exact congrArg (tensorLeft (plusOrdinal.obj r) ⋙ ·)
    (Functor.toCatHom_toFunctor adjoinBot)

/-- A path starting with `g` and followed by a positive endopath acts by
forgetting bottom preservation and then left ordinal sum. -/
theorem ordinalInterpretation_map_g_comp_eq (r : plus ⟶ plus) :
    (ordinalInterpretation.map (g ≫ r)).toFunctor =
      forgetBot ⋙ tensorLeft (plusOrdinal.obj r) := by
  rw [ordinalInterpretation.map_comp, ordinalInterpretation_map_g]
  -- Cat composition uses the underlying functor composition.
  erw [Cat.Hom.comp_toFunctor, ordinalInterpretation_map_eq_tensorLeft]
  exact congrArg (· ⋙ tensorLeft (plusOrdinal.obj r))
    (Functor.toCatHom_toFunctor forgetBot)

/-- A nonempty negative endopath acts by forgetting bottom preservation,
adding a fixed left block, and freely adjoining a new bottom vertex. -/
theorem ordinalInterpretation_map_g_comp_comp_f_eq (r : plus ⟶ plus) :
    (ordinalInterpretation.map (g ≫ (r ≫ f))).toFunctor =
      forgetBot ⋙ tensorLeft (plusOrdinal.obj r) ⋙ adjoinBot := by
  rw [ordinalInterpretation.map_comp, ordinalInterpretation_map_g]
  -- Cat composition uses the underlying functor composition.
  erw [Cat.Hom.comp_toFunctor, ordinalInterpretation_map_comp_f_eq]
  exact congrArg (· ⋙ tensorLeft (plusOrdinal.obj r) ⋙ adjoinBot)
    (Functor.toCatHom_toFunctor forgetBot)

/-- Appending a positive block and `f` to a positive path adds the block on the
left and freely adjoins a bottom vertex. -/
@[simp]
theorem botOrdinal_obj_comp_comp_f (p r : plus ⟶ plus) :
    botOrdinal.obj (p ≫ (r ≫ f)) =
      adjoinBot.obj (plusOrdinal.obj r ⊗ plusOrdinal.obj p) := by
  rw [botOrdinal_obj, ordinalInterpretation.map_comp]
  erw [Cat.Hom.comp_obj, ordinalInterpretation_map_comp_f_eq]
  -- tensorLeft acts by tensor product; plusOrdinal is evaluation at the empty ordinal.
  rfl

/-- Appending `g` and a positive block to a mixed path forgets bottom
preservation and adds the fixed block on the left. -/
@[simp]
theorem plusOrdinal_obj_comp_g_comp (p : plus ⟶ minus) (r : plus ⟶ plus) :
    plusOrdinal.obj (p ≫ (g ≫ r)) =
      plusOrdinal.obj r ⊗ forgetBot.obj (botOrdinal.obj p) := by
  rw [plusOrdinal_obj, ordinalInterpretation.map_comp]
  erw [Cat.Hom.comp_obj, ordinalInterpretation_map_g_comp_eq]
  -- tensorLeft acts by tensor product; botOrdinal is evaluation at the empty ordinal.
  rfl

/-- Appending a nonempty negative block to a mixed path forgets bottom
preservation, adds its interior block on the left, and adjoins a new bottom. -/
@[simp]
theorem botOrdinal_obj_comp_g_comp_comp_f (p : plus ⟶ minus) (r : plus ⟶ plus) :
    botOrdinal.obj (p ≫ (g ≫ (r ≫ f))) =
      adjoinBot.obj (plusOrdinal.obj r ⊗ forgetBot.obj (botOrdinal.obj p)) := by
  rw [botOrdinal_obj, ordinalInterpretation.map_comp]
  erw [Cat.Hom.comp_obj, ordinalInterpretation_map_g_comp_comp_f_eq]
  -- tensorLeft acts by tensor product; botOrdinal is evaluation at the empty ordinal.
  rfl

/-- Right whiskering a positive cell by a mixed path adds its positive block
on the left, then freely adjoins a bottom vertex. -/
theorem botOrdinal_map_whiskerRight_comp_f {p q : plus ⟶ plus}
    (α : p ⟶ q) (r : plus ⟶ plus) :
    botOrdinal.map (α ▷ (r ≫ f)) =
      eqToHom (botOrdinal_obj_comp_comp_f p r) ≫
        adjoinBot.map (plusOrdinal.obj r ◁ plusOrdinal.map α) ≫
          eqToHom (botOrdinal_obj_comp_comp_f q r).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [botOrdinal_map]
  exact ordinalInterpretation.map₂_whiskerRight_app_heq α (r ≫ f)
    (tensorLeft (C := AugmentedSimplexCategory) (plusOrdinal.obj r) ⋙ adjoinBot)
    (ordinalInterpretation_map_comp_f_eq r) .star

/-- Right whiskering a mixed cell by a path ending at `plus` forgets bottom
preservation and adds the remaining positive block on the left. -/
theorem plusOrdinal_map_whiskerRight_g_comp {p q : plus ⟶ minus}
    (α : p ⟶ q) (r : plus ⟶ plus) :
    plusOrdinal.map (α ▷ (g ≫ r)) =
      eqToHom (plusOrdinal_obj_comp_g_comp p r) ≫
        (plusOrdinal.obj r ◁ forgetBot.map (botOrdinal.map α)) ≫
          eqToHom (plusOrdinal_obj_comp_g_comp q r).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [plusOrdinal_map]
  exact ordinalInterpretation.map₂_whiskerRight_app_heq α (g ≫ r)
    (forgetBot ⋙ tensorLeft (plusOrdinal.obj r))
    (ordinalInterpretation_map_g_comp_eq r) .star

/-- Right whiskering a mixed cell by a nonempty negative endopath forgets
bottom preservation, adds its interior block, and freely adjoins a new bottom. -/
theorem botOrdinal_map_whiskerRight_g_comp_comp_f {p q : plus ⟶ minus}
    (α : p ⟶ q) (r : plus ⟶ plus) :
    botOrdinal.map (α ▷ (g ≫ (r ≫ f))) =
      eqToHom (botOrdinal_obj_comp_g_comp_comp_f p r) ≫
        adjoinBot.map (plusOrdinal.obj r ◁ forgetBot.map (botOrdinal.map α)) ≫
          eqToHom (botOrdinal_obj_comp_g_comp_comp_f q r).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [botOrdinal_map]
  exact ordinalInterpretation.map₂_whiskerRight_app_heq α (g ≫ (r ≫ f))
    (forgetBot ⋙ tensorLeft (plusOrdinal.obj r) ⋙ adjoinBot)
    (ordinalInterpretation_map_g_comp_comp_f_eq r) .star

end TauCeti.WalkingAdjunction
