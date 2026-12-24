/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The indexing map for split augmented simplicial objects

The opposite of adjoining a new bottom element to a nonempty finite ordinal induces a final
map of nerves. The category of bottom-preserving maps also accepts the empty ordinal under
the same construction, whose image is terminal on passing to opposites. These are the two
indexing facts for computing the realization of a split augmented simplicial object by its
augmentation. Dually, the opposite of the map of nerves induced by adjoining a bottom element is
final, and the image of the empty ordinal is initial, which computes the totalization of a split
coaugmented cosimplicial object.

Diagrams in a quasicategory in a universe `u` are indexed by simplicial sets in the same universe,
so the facts are also stated for the universe lifts of the nerves.

## References

* J. Lurie, *Higher Algebra*, §4.7.2.
-/

public section

universe u

open CategoryTheory Limits Simplicial SSet

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- The restriction map from simplicial indices to split augmented simplicial indices is
final. Here the index in degree `n` is the ordinal `[n+1]` with its first vertex distinguished. -/
theorem isFinal_nerveMap_inclusion_comp_adjoinBot_op :
    SSet.IsFinal (nerveMap (inclusion ⋙ adjoinBot).op) := by
  have := adjoinBotInclusionAdjunction.op.isRightAdjoint
  exact Functor.isFinal_nerveMap_of_isRightAdjoint _

/-- The restriction map from simplicial indices to split augmented simplicial indices, lifted to
any universe, is final. -/
theorem isFinal_uliftFunctor_map_nerveMap_inclusion_comp_adjoinBot_op :
    SSet.IsFinal (SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot).op)) := by
  have := adjoinBotInclusionAdjunction.op.isRightAdjoint
  exact Functor.isFinal_uliftFunctor_map_nerveMap_of_isRightAdjoint.{u} _

/-- The restriction map from cosimplicial indices to split coaugmented cosimplicial indices, lifted
to any universe, has a final opposite. -/
theorem isFinal_opFunctor_map_uliftFunctor_map_nerveMap_inclusion_comp_adjoinBot :
    SSet.IsFinal
      (opFunctor.map (SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot)))) := by
  have := adjoinBotInclusionAdjunction.isLeftAdjoint
  exact Functor.isFinal_opFunctor_map_uliftFunctor_map_nerveMap_of_isLeftAdjoint.{u} _

/-- The one-element ordinal, obtained by adjoining a bottom element to the empty ordinal, is an
initial object of the category of bottom-preserving maps. -/
noncomputable def isInitialAdjoinBotObjStar : IsInitial (adjoinBot.obj .star) :=
  have := adjoinBotAdjunction.isLeftAdjoint
  IsInitial.isInitialObj adjoinBot _ WithInitial.starInitial

/-- The augmentation index of a split augmented simplicial object is terminal. -/
theorem isTerminalVertex_adjoinBot_obj_star :
    (nerve BotPreservingᵒᵖ).IsTerminalVertex
      (nerveEquiv.symm (Opposite.op (adjoinBot.obj .star))) :=
  (nerve.isTerminalVertex_iff _).2 ⟨isInitialAdjoinBotObjStar.op⟩

/-- The augmentation index of a split augmented simplicial object is terminal, also after lifting
the nerve to any universe. -/
theorem isTerminalVertex_uliftFunctorObjEquiv_adjoinBot_obj_star :
    (SSet.uliftFunctor.{u}.obj (nerve BotPreservingᵒᵖ)).IsTerminalVertex
      ((nerve BotPreservingᵒᵖ).uliftFunctorObjEquiv _
        (nerveEquiv.symm (Opposite.op (adjoinBot.obj .star)))) :=
  (nerve.isTerminalVertex_uliftFunctorObjEquiv_iff _).2 ⟨isInitialAdjoinBotObjStar.op⟩

/-- The coaugmentation index of a split coaugmented cosimplicial object is initial, also after
lifting the nerve to any universe. -/
theorem isInitialVertex_uliftFunctorObjEquiv_adjoinBot_obj_star :
    (SSet.uliftFunctor.{u}.obj (nerve BotPreserving)).IsInitialVertex
      ((nerve BotPreserving).uliftFunctorObjEquiv _ (nerveEquiv.symm (adjoinBot.obj .star))) :=
  (nerve.isInitialVertex_uliftFunctorObjEquiv_iff _).2 ⟨isInitialAdjoinBotObjStar⟩

end TauCeti.AugmentedSimplexCategory
