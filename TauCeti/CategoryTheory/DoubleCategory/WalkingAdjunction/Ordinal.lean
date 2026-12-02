/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Universal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# Walking adjunction cells as finite ordinal maps

Interpret the generating adjunction by freely adjoining a bottom vertex to a finite
ordinal, with the forgetful functor as right adjoint. Evaluating the resulting
endomorphism functors at the empty ordinal gives `plusOrdinal`, from the endomorphism
category at `plus` to the augmented simplex category. In particular, the path `(fg)ⁿ`
is sent to the ordinal with `n` elements, including the empty path and empty ordinal.

This supplies the cells-to-ordinals direction of the simplex description of the walking
adjunction. The interpretation retains the specified unit and counit, rather than only
the two generating functors.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the universal extension of the walking adjunction and Mathlib's conversion of
ordinary adjunctions to adjunctions in `Cat`, by Joël Riou.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory
open TauCeti.AugmentedSimplexCategory
open _root_.AugmentedSimplexCategory
open Simplicial

/-- The finite-ordinal interpretation of the full specified generating adjunction.
Its object map is exposed because it indexes the interpreted functors and cells. -/
@[expose]
def ordinalInterpretation : StrictPseudofunctor WalkingAdjunction Cat :=
  adjoinBotAdjunction.toCat.walkingExtension

@[simp]
theorem ordinalInterpretation_obj_plus :
    ordinalInterpretation.obj plus = Cat.of AugmentedSimplexCategory := (rfl)

@[simp]
theorem ordinalInterpretation_obj_minus :
    ordinalInterpretation.obj minus = Cat.of TauCeti.SimplexCategory.BotPreserving := (rfl)

@[simp]
theorem ordinalInterpretation_map_f :
    ordinalInterpretation.map f = adjoinBot.toCatHom :=
  adjoinBotAdjunction.toCat.walkingExtension_map_f

@[simp]
theorem ordinalInterpretation_map_g :
    ordinalInterpretation.map g = forgetBot.toCatHom :=
  adjoinBotAdjunction.toCat.walkingExtension_map_g

/-- Interpretation recovers both the unit and counit of the finite-ordinal adjunction. -/
@[simp]
theorem ordinalInterpretation_mapAdjunction_heq :
    HEq (ordinalInterpretation.mapAdjunction adjunction) adjoinBotAdjunction.toCat :=
  adjoinBotAdjunction.toCat.walkingExtension_mapAdjunction_heq

/-- Interpret an endopath as a finite ordinal by applying its functor to the empty
ordinal. The object map is exposed because it occurs in the types of interpreted maps. -/
@[expose]
def plusOrdinal : (plus ⟶ plus) ⥤ AugmentedSimplexCategory where
  obj p := (ordinalInterpretation.map p).toFunctor.obj .star
  map α := (ordinalInterpretation.map₂ α).toNatTrans.app .star
  map_id p := by
    rw [ordinalInterpretation.map₂_id]
    rfl
  map_comp α β := by
    rw [ordinalInterpretation.map₂_comp]
    rfl

/-- The object is the value of the interpreted path functor at the empty ordinal. -/
theorem plusOrdinal_obj (p : plus ⟶ plus) :
    plusOrdinal.obj p = (ordinalInterpretation.map p).toFunctor.obj .star := (rfl)

/-- Interpret a cell by evaluating the natural transformation supplied by the universal
extension, so equality of presented cells gives equality of actual monotone maps. -/
theorem plusOrdinal_map {p q : plus ⟶ plus} (α : p ⟶ q) :
    plusOrdinal.map α = (ordinalInterpretation.map₂ α).toNatTrans.app .star := (rfl)

/-- The empty path acts as the identity functor. -/
@[simp]
theorem plusOrdinal_obj_id : plusOrdinal.obj (𝟙 plus) = .star := by
  rw [plusOrdinal_obj, ordinalInterpretation.map_id]
  rfl

/-- Each pair `f,g` acts by adjoining one bottom vertex, at any starting ordinal. -/
theorem ordinalInterpretation_loopPow_obj (n : ℕ) (X : AugmentedSimplexCategory) :
    (ordinalInterpretation.map ((f ≫ g).loopPow n)).toFunctor.obj X =
      ((adjoinBot ⋙ forgetBot).obj)^[n] X := by
  induction n with
  | zero =>
    erw [Quiver.Path.loopPow_zero, ordinalInterpretation.map_id]
    rfl
  | succ n ih =>
    rw [Quiver.Path.loopPow_succ]
    erw [ordinalInterpretation.map_comp, Cat.Hom.comp_obj, ih]
    erw [ordinalInterpretation.map_comp, ordinalInterpretation_map_f,
      ordinalInterpretation_map_g, Function.iterate_succ_apply']
    rfl

/-- An alternating endopath with `n` pairs becomes the ordinal with `n` elements. -/
@[simp]
theorem plusOrdinal_obj_loopPow (n : ℕ) :
    plusOrdinal.obj ((f ≫ g).loopPow n) = ofCard n := by
  rw [plusOrdinal_obj, ordinalInterpretation_loopPow_obj,
    iterate_adjoinBot_forgetBot_obj_star]

/-- The two directions of the simplex comparison are inverse on objects. -/
@[simp]
theorem plusOrdinal_obj_plusSimplex_obj (X : AugmentedSimplexCategory) :
    plusOrdinal.obj (plusSimplex.obj X) = X := by
  rw [← ofCard_card X, plusSimplex_obj_ofCard, plusOrdinal_obj_loopPow]

/-- Interpreting a path and realizing its ordinal recovers the original path. -/
@[simp]
theorem plusSimplex_obj_plusOrdinal_obj (p : plus ⟶ plus) :
    plusSimplex.obj (plusOrdinal.obj p) = p := by
  obtain ⟨X, rfl⟩ := plusSimplex_obj_bijective.surjective p
  rw [plusOrdinal_obj_plusSimplex_obj]

/-- The generating unit is the unique map from the empty ordinal to a singleton. -/
@[simp]
theorem plusOrdinal_map_unit :
    plusOrdinal.map unit = WithInitial.starInitial.to (.of ⦋0⦌) :=
  WithInitial.starInitial.hom_ext _ _

/-- Inserting the unit after one pair is the coface taking the old vertex to `1`. -/
-- Use explicitly: bicategory simp rules expand these pastings into coherence factors.
theorem plusOrdinal_map_whiskerLeft_unit :
    plusOrdinal.map ((f ≫ g) ◁ unit) = inclusion.map (SimplexCategory.δ 0) := by
  -- Normalize the Cat endpoint instances before rewriting the universal extension.
  change (adjoinBotAdjunction.toCat.walkingExtension.map₂
    ((f ≫ g) ◁ unit)).toNatTrans.app .star = _
  simp only [Pseudofunctor.map₂_whisker_left, StrictPseudofunctor.mapComp_eq_eqToIso,
    Bicategory.Adjunction.walkingExtension_map₂_unit, eqToIso.hom, eqToIso.inv]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app]
  -- The evaluated concrete paths have singleton and two-vertex ordinal boundaries;
  -- their equality transports are identities in the augmented simplex category.
  change (𝟙 _ ≫ (𝟙 _ ≫ adjoinBotAdjunction.unit.app (.of ⦋0⦌) ≫ 𝟙 _) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
  convert adjoinBotAdjunction_unit_app_of 0 using 1
  rfl

/-- Inserting the unit before one pair is the other coface, taking the old vertex to `0`. -/
theorem plusOrdinal_map_unit_whiskerRight :
    plusOrdinal.map (unit ▷ (f ≫ g)) = inclusion.map (SimplexCategory.δ 1) := by
  -- Normalize the Cat endpoint instances before rewriting the universal extension.
  change (adjoinBotAdjunction.toCat.walkingExtension.map₂
    (unit ▷ (f ≫ g))).toNatTrans.app .star = _
  simp only [Pseudofunctor.map₂_whisker_right, StrictPseudofunctor.mapComp_eq_eqToIso,
    Bicategory.Adjunction.walkingExtension_map₂_unit, eqToIso.hom, eqToIso.inv]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app,
    Cat.eqToHom_app, Cat.whiskerRight_app]
  -- Evaluate the concrete path functor and its transports at the empty ordinal.
  change (𝟙 _ ≫ (adjoinBot ⋙ forgetBot).map
    (𝟙 _ ≫ adjoinBotAdjunction.unit.app .star ≫ 𝟙 _) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
  apply _root_.AugmentedSimplexCategory.hom_ext
  ext i : 2
  fin_cases i
  erw [Functor.comp_map, forgetBot_map_toOrderHom,
    TauCeti.SimplexCategory.BotPreserving.hom_toOrderHom_zero,
    toOrderHom_inclusion_map, TauCeti.SimplexCategory.toOrderHom_δ_apply]
  -- Normalize the finite vertex types inherited from the interpreted boundaries.
  change (0 : Fin 2) = (1 : Fin 2).succAbove (0 : Fin 1)
  decide

/-- Removing the middle `g,f` is the degeneracy identifying the two vertices. -/
theorem plusOrdinal_map_counit :
    plusOrdinal.map ((f ◁ counit) ▷ g) = inclusion.map (SimplexCategory.σ (0 : Fin 1)) := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  ext i : 2
  -- The concrete target path evaluates to the singleton ordinal.
  change (_ : Fin 1) = _
  exact Subsingleton.elim _ _

/-- The two unit insertions are distinct cells of the presented walking adjunction. -/
theorem unit_whiskerRight_ne_whiskerLeft_unit :
    unit ▷ (f ≫ g) ≠ (f ≫ g) ◁ unit := by
  intro h
  have h' := congrArg (fun α : f ≫ g ⟶ (f ≫ g) ≫ (f ≫ g) ↦ plusOrdinal.map α) h
  erw [plusOrdinal_map_unit_whiskerRight, plusOrdinal_map_whiskerLeft_unit] at h'
  have hδ := inclusion.map_injective h'
  exact (by decide : (1 : Fin 2) ≠ 0) (SimplexCategory.δ_injective hδ)

end TauCeti.WalkingAdjunction
