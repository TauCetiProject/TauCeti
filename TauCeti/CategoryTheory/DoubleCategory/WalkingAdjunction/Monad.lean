/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Whiskering

/-!
# The bottom-vertex monad under simplex realization

The simplex realization intertwines the monad of freely adjoining a bottom
vertex with the monad of appending the generating adjoint pair `f,g`.
The comparison of their underlying functors also preserves the unit and
multiplication, including at the empty ordinal. The equations below retain
all boundary transports as ordinary equalities of cells.

These are the compatibility laws needed to extend realization to the mixed
hom-category: transpose a map between free bottom-vertex objects across the
postcomposition adjunction. The unit law gives identities and the multiplication
law gives composition for that extension.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite Simplicial
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory

/-- Realization carries insertion of a bottom vertex to the unit of the
postcomposition adjunction, with the target path transported by the
underlying functor comparison. -/
theorem plusSimplex_map_adjoinBotAdjunction_unit_app (X : AugmentedSimplexCategory) :
    plusSimplex.map (adjoinBotAdjunction.unit.app X) =
      (adjunction.postcomp plus).unit.app (plusSimplex.obj X) ≫
        eqToHom (plusSimplex_obj_adjoinBot X).symm := by
  apply eq_of_heq
  refine HEq.trans (b := (adjunction.postcomp plus).unit.app (plusSimplex.obj X))
    ?_ (comp_eqToHom_heq _ _).symm
  cases X with
  | star =>
    -- Both units at the empty ordinal are the initial augmentation. The
    -- opposite-comonad component is the hom-category adjunction unit.
    have h : adjoinBotAdjunction.unit.app .star =
        WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌) :=
      WithInitial.starInitial.hom_ext _ _
    rw [h, CategoryTheory.Bicategory.Adjunction.postcomp_unit_app,
      plusSimplex_obj_star, adjunction_unit]
    exact heq_of_eq plusSimplex_map_unit
  | of X =>
    obtain ⟨n⟩ := X
    rw [adjoinBotAdjunction_unit_app_of]
    -- The nonempty ordinal and opposite-path wrappers compute to the
    -- resolution boundaries used by the coface formula.
    erw [plusSimplex_map_δ,
      CategoryTheory.Comonad.resolutionFace_zero_app]
    exact heq_of_eq (plusComonad_ε_app_eq_unit _)

/-- Realization carries collapse of the two newly adjoined bottom vertices to
multiplication of the postcomposition monad. The source comparison applies the
underlying functor comparison twice. -/
theorem plusSimplex_map_adjoinBotAdjunction_toMonad_μ_app (X : AugmentedSimplexCategory) :
    plusSimplex.map (adjoinBotAdjunction.toMonad.μ.app X) =
      eqToHom ((plusSimplex_obj_adjoinBot ((adjoinBot ⋙ forgetBot).obj X)).trans
        (congrArg (fun p : plus ⟶ plus ↦ (p ≫ f) ≫ g)
          (plusSimplex_obj_adjoinBot X))) ≫
      (adjunction.postcomp plus).toMonad.μ.app (plusSimplex.obj X) ≫
      eqToHom (plusSimplex_obj_adjoinBot X).symm := by
  apply eq_of_heq
  refine HEq.trans (b := (adjunction.postcomp plus).toMonad.μ.app (plusSimplex.obj X))
    ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  -- Expand only the monad components, giving their dependent boundaries the
  -- concrete functor types before rewriting the free bottom-vertex object.
  change plusSimplex.map (forgetBot.map (adjoinBotAdjunction.counit.app
    (TauCeti.SimplexCategory.BotPreserving.mk X.card))) ≍
      ((adjunction.postcomp plus).counit.app (plusSimplex.obj X ≫ f)) ▷ g
  rw [adjoinBotAdjunction_counit_app_mk]
  -- The inclusion and wide-subcategory functors compute to the underlying
  -- simplex map; fix those boundary types before applying its component lemma.
  change plusSimplex.map (inclusion.map
    (TauCeti.SimplexCategory.BotPreserving.σ (n := X.card) 0).hom) ≍ _
  rw [TauCeti.SimplexCategory.BotPreserving.σ_hom]
  cases X with
  | star =>
    rw [plusSimplex_obj_star]
    -- The postcomposition functor object is the empty path followed by f;
    -- erw crosses that object-map wrapper before expanding the counit.
    erw [CategoryTheory.Bicategory.Adjunction.postcomp_counit_app, adjunction_counit]
    exact heq_of_eq plusSimplex_map_counit
  | of X =>
    obtain ⟨n⟩ := X
    -- The augmented cardinality and inclusion wrappers reduce to the nonempty
    -- codegeneracy boundaries, allowing the resolution operator formula.
    erw [plusSimplex_map_σ, CategoryTheory.Comonad.resolutionDegeneracy_zero_app]
    exact heq_of_eq (plusComonad_δ_app_eq_counit _)

/-- Realization intertwines the bottom-vertex monad and the postcomposition
monad. The comparison consists of the equalities of their free path boundaries. -/
def plusSimplexMonadComparison :
    (adjoinBotAdjunction.toMonad : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory) ⋙
      plusSimplex ≅ plusSimplex ⋙
        ((adjunction.postcomp plus).toMonad : (plus ⟶ plus) ⥤ (plus ⟶ plus)) :=
  eqToIso adjoinBot_forgetBot_comp_plusSimplex

/-- The comparison at an ordinal identifies its realized extension with the
realized path followed by `f,g`. -/
@[simp]
theorem plusSimplexMonadComparison_hom_app (X : AugmentedSimplexCategory) :
    plusSimplexMonadComparison.hom.app X = eqToHom (plusSimplex_obj_adjoinBot X) := by
  exact eqToHom_app adjoinBot_forgetBot_comp_plusSimplex X

/-- The inverse comparison removes the same free path boundary transport. -/
@[simp]
theorem plusSimplexMonadComparison_inv_app (X : AugmentedSimplexCategory) :
    plusSimplexMonadComparison.inv.app X = eqToHom (plusSimplex_obj_adjoinBot X).symm := by
  exact eqToHom_app adjoinBot_forgetBot_comp_plusSimplex.symm X

/-- The comparison respects insertion of the bottom vertex. -/
theorem plusSimplexMonadComparison_unit (X : AugmentedSimplexCategory) :
    plusSimplex.map (adjoinBotAdjunction.toMonad.η.app X) ≫
      plusSimplexMonadComparison.hom.app X =
        (adjunction.postcomp plus).toMonad.η.app (plusSimplex.obj X) := by
  rw [plusSimplexMonadComparison_hom_app]
  exact (comp_eqToHom_iff (plusSimplex_obj_adjoinBot X) _ _).2
    (plusSimplex_map_adjoinBotAdjunction_unit_app X)

/-- The comparison respects collapse of two successive bottom vertices. -/
theorem plusSimplexMonadComparison_mul (X : AugmentedSimplexCategory) :
    plusSimplex.map (adjoinBotAdjunction.toMonad.μ.app X) ≫
      plusSimplexMonadComparison.hom.app X =
        plusSimplexMonadComparison.hom.app (adjoinBotAdjunction.toMonad.obj X) ≫
          (adjunction.postcomp plus).toMonad.map (plusSimplexMonadComparison.hom.app X) ≫
            (adjunction.postcomp plus).toMonad.μ.app (plusSimplex.obj X) := by
  simp only [plusSimplexMonadComparison_hom_app]
  -- The comparison components use concrete path boundaries: erw unfolds
  -- adjoinBotAdjunction.toMonad.obj to (adjoinBot ⋙ forgetBot).obj and the
  -- postcomposition monad's object map to p ↦ (p ≫ f) ≫ g.
  erw [eqToHom_map]
  apply (comp_eqToHom_iff (plusSimplex_obj_adjoinBot X) _ _).2
  -- Normalize the two monad endofunctors to their free path boundaries; otherwise
  -- rewriting cannot identify the dependent composite transports.
  change plusSimplex.map (adjoinBotAdjunction.toMonad.μ.app X) =
    (eqToHom (plusSimplex_obj_adjoinBot ((adjoinBot ⋙ forgetBot).obj X)) ≫
      eqToHom (congrArg (fun p : plus ⟶ plus ↦ (p ≫ f) ≫ g)
        (plusSimplex_obj_adjoinBot X)) ≫
      (adjunction.postcomp plus).toMonad.μ.app (plusSimplex.obj X)) ≫
        eqToHom (plusSimplex_obj_adjoinBot X).symm
  -- erw reduces the source of the postcomposition monad multiplication from
  -- its iterated object map to (((p ≫ f) ≫ g) ≫ f) ≫ g before composing transports.
  erw [eqToHom_trans_assoc, Category.assoc]
  exact plusSimplex_map_adjoinBotAdjunction_toMonad_μ_app X

end TauCeti.WalkingAdjunction
