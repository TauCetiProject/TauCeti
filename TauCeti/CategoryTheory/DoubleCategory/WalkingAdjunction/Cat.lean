/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Universal
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# The walking adjunction interpreted by an adjunction of functors

An ordinary adjunction `L ⊣ R` between categories gives a specified adjunction in `Cat`, and
hence a strict 2-functor out of the walking adjunction. This file computes its values: the
interpreted unit and counit have the components of the original unit and counit, and the
alternating endopaths act on objects by iterating the monad `L ⋙ R` and the comonad `R ⋙ L`.

These formulas evaluate the finite-ordinal interpretations of walking adjunction cells, whose
adjunctions add a bottom vertex to finite ordinals.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.

Reuse Mathlib's conversion of ordinary adjunctions to adjunctions in `Cat`, by Joël Riou.
-/

public section

universe v u

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {L : C ⥤ D} {R : D ⥤ C}
  (adj : L ⊣ R)

/-- The interpreted unit has the components of the original unit. -/
theorem _root_.CategoryTheory.Adjunction.toCat_walkingExtension_map₂_unit_app (X : C) :
    (adj.toCat.walkingExtension.map₂ unit).toNatTrans.app X = adj.unit.app X := by
  rw [Bicategory.Adjunction.walkingExtension_map₂_unit]
  -- Cat evaluation needs the concrete endpoints unfolded to match its dependent
  -- hom-category instances, so use erw rather than rw for these component formulas.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app]
  -- The identity path and f ≫ g evaluate to the identity functor and the monad;
  -- Adjunction.toCat retains the ordinary unit as its natural transformation.
  change 𝟙 _ ≫ adj.unit.app X ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The interpreted counit has the components of the original counit. -/
theorem _root_.CategoryTheory.Adjunction.toCat_walkingExtension_map₂_counit_app (Y : D) :
    (adj.toCat.walkingExtension.map₂ counit).toNatTrans.app Y = adj.counit.app Y := by
  rw [Bicategory.Adjunction.walkingExtension_map₂_counit]
  -- Unfold the concrete endpoints to match Cat's dependent component formulas.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app]
  -- The path g ≫ f and the identity evaluate to the comonad and the identity functor;
  -- Adjunction.toCat retains the ordinary counit as its natural transformation.
  change 𝟙 _ ≫ adj.counit.app Y ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- Each pair `f,g` acts by the monad `L ⋙ R`. -/
theorem _root_.CategoryTheory.Adjunction.toCat_walkingExtension_map_loopPow_f_comp_g_obj
    (n : ℕ) (X : C) :
    (adj.toCat.walkingExtension.map ((f ≫ g).loopPow n)).toFunctor.obj X =
      ((L ⋙ R).obj)^[n] X := by
  -- Path.loopPow is defined on the generating quiver, whereas map_id/map_comp
  -- use the category on WalkingAdjunction. The endpoint and category instances
  -- agree after unfolding these wrappers; erw permits that matching.
  induction n with
  | zero =>
    erw [Quiver.Path.loopPow_zero, adj.toCat.walkingExtension.map_id]
    -- The identity functor fixes X, and the zeroth iterate is the identity function.
    rfl
  | succ n ih =>
    rw [Quiver.Path.loopPow_succ]
    erw [adj.toCat.walkingExtension.map_comp, Cat.Hom.comp_obj, ih]
    erw [adj.toCat.walkingExtension.map_comp, Bicategory.Adjunction.walkingExtension_map_f,
      Bicategory.Adjunction.walkingExtension_map_g, Function.iterate_succ_apply']
    -- The Cat composite is the functor composite, whose object map is function composition.
    rfl

/-- Each pair `g,f` acts by the comonad `R ⋙ L`. -/
theorem _root_.CategoryTheory.Adjunction.toCat_walkingExtension_map_loopPow_g_comp_f_obj
    (n : ℕ) (Y : D) :
    (adj.toCat.walkingExtension.map ((g ≫ f).loopPow n)).toFunctor.obj Y =
      ((R ⋙ L).obj)^[n] Y := by
  -- As above, erw matches the quiver and category descriptions of the paths.
  induction n with
  | zero =>
    erw [Quiver.Path.loopPow_zero, adj.toCat.walkingExtension.map_id]
    -- The identity functor fixes Y, and the zeroth iterate is the identity function.
    rfl
  | succ n ih =>
    rw [Quiver.Path.loopPow_succ]
    erw [adj.toCat.walkingExtension.map_comp, Cat.Hom.comp_obj, ih]
    erw [adj.toCat.walkingExtension.map_comp, Bicategory.Adjunction.walkingExtension_map_g,
      Bicategory.Adjunction.walkingExtension_map_f, Function.iterate_succ_apply']
    -- The Cat composite is the functor composite, whose object map is function composition.
    rfl

end TauCeti.WalkingAdjunction
