/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The indexing map for split augmented simplicial objects

The opposite of adjoining a new bottom element to a nonempty finite ordinal induces a final
map of nerves. The category of bottom-preserving maps also accepts the empty ordinal under
the same construction, whose image is terminal on passing to opposites. These are the two
indexing facts for computing the realization of a split augmented simplicial object by its
augmentation.

## References

* J. Lurie, *Higher Algebra*, §4.7.2.
-/

public section

open CategoryTheory Limits Simplicial SSet

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- Adjoining a bottom element to a nonempty ordinal is left adjoint to forgetting
bottom preservation. This is the restriction of the augmented adjunction. -/
private noncomputable def adjoinBotInclusionAdjunction :
    inclusion ⋙ adjoinBot ⊣ wideSubcategoryInclusion preservesBot :=
  adjoinBotAdjunction.restrictFullyFaithful
    (.ofFullyFaithful inclusion) (.ofFullyFaithful (𝟭 BotPreserving)) (Iso.refl _) (Iso.refl _)

/-- The restriction map from simplicial indices to split augmented simplicial indices is
final. Here the index in degree `n` is the ordinal `[n+1]` with its first vertex distinguished. -/
theorem isFinal_nerveMap_inclusion_comp_adjoinBot_op :
    SSet.IsFinal (nerveMap (inclusion ⋙ adjoinBot).op) := by
  have := adjoinBotInclusionAdjunction.op.isRightAdjoint
  exact Functor.isFinal_nerveMap_of_isRightAdjoint _

/-- The augmentation index of a split augmented simplicial object is terminal. -/
theorem isTerminalVertex_adjoinBot_obj_star :
    (nerve BotPreservingᵒᵖ).IsTerminalVertex
      (nerveEquiv.symm (Opposite.op (adjoinBot.obj .star))) := by
  have := adjoinBotAdjunction.isLeftAdjoint
  exact (nerve.isTerminalVertex_iff _).2
    ⟨IsInitial.op _ (IsInitial.isInitialObj adjoinBot _ WithInitial.starInitial)⟩

end TauCeti.AugmentedSimplexCategory
