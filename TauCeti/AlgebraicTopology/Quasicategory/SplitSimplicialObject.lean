/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction.Final

/-!
# Split augmented simplicial objects are colimit diagrams

Let `BotPreserving` be the category of nonempty finite ordinals and monotone maps preserving the
least element, the category `Δ_{-∞}` of Higher Algebra. Adjoining a least element is a functor
`adjoinBot : AugmentedSimplexCategory ⥤ BotPreserving`. An augmented simplicial object of a
quasicategory `C` is split if it extends along `adjoinBot.op` to a map `X` from the nerve of
`BotPreservingᵒᵖ` to `C`. Its underlying simplicial object is then the restriction of `X` along
`(inclusion ⋙ adjoinBot).op`, and its augmentation object is the value of `X` at
`adjoinBot.obj .star`, the one-element ordinal.

A split augmented simplicial object is a colimit diagram: the image under `X` of a cocone in the
nerve of `BotPreservingᵒᵖ` under the inclusion of the simplicial indices, with cone point the
augmentation index, is a colimit cocone
(`TauCeti.AugmentedSimplexCategory.isColimit_map_inclusion_comp_adjoinBot_op`). So the augmentation
object is a colimit of the simplicial object
(`TauCeti.AugmentedSimplexCategory.exists_isColimit_inclusion_comp_adjoinBot_op`), and every map of
quasicategories preserves this colimit
(`TauCeti.AugmentedSimplexCategory.isColimit_map_map_inclusion_comp_adjoinBot_op`). Dually, a split
coaugmented cosimplicial object, that is a map to `C` from the nerve of `BotPreserving`, is a limit
diagram that every map of quasicategories preserves
(`TauCeti.AugmentedSimplexCategory.isLimit_map_inclusion_comp_adjoinBot`,
`TauCeti.AugmentedSimplexCategory.exists_isLimit_inclusion_comp_adjoinBot`,
`TauCeti.AugmentedSimplexCategory.isLimit_map_map_inclusion_comp_adjoinBot`).

Bar resolutions of adjunctions become split after applying the right adjoint, and the
Barr–Beck–Lurie theorem characterizes monadic functors through the simplicial objects that they
split.

The indexing categories are small, and `C` may live in any universe `u`, so the nerves are lifted to
`u`.

## References

* J. Lurie, *Higher Algebra*, Notation 4.7.2.1, Definition 4.7.2.2 and Remarks 4.7.2.3 and 4.7.2.4.
* J. Lurie, *Higher Topos Theory*, Lemma 6.1.3.16.
-/

public section

universe u

open CategoryTheory Opposite Simplicial SSet

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

variable {C D : SSet.{u}}

section Simplicial

variable (X : SSet.uliftFunctor.{u}.obj (nerve BotPreservingᵒᵖ) ⟶ C)
  {c : (coslice (SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot).op))) _⦋0⦌}
  (hc : (coslice.π _).app _ c =
    (nerve BotPreservingᵒᵖ).uliftFunctorObjEquiv (op ⦋0⦌)
      (nerveEquiv.symm (op (adjoinBot.obj .star))))

include hc in
/-- **A split augmented simplicial object is a colimit diagram** (HA Remark 4.7.2.3). Let `X` be a
map from the nerve of `BotPreservingᵒᵖ` to a quasicategory `C`. The image under `X` of a cocone
under the inclusion of the simplicial indices, with cone point the augmentation index, is a colimit
cocone under the simplicial object underlying `X`. -/
theorem isColimit_map_inclusion_comp_adjoinBot_op [C.Quasicategory]
    {r : SSet.uliftFunctor.{u}.obj (nerve SimplexCategoryᵒᵖ) ⟶ C}
    (h : 𝟙 _ ≫ SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot).op) ≫ X = r) :
    coslice.IsColimit r ((coslice.map (𝟙 _) X h).app _ c) :=
  isTerminalVertex_uliftFunctorObjEquiv_adjoinBot_obj_star.isColimit_map_of_isFinal
    isFinal_uliftFunctor_map_nerveMap_inclusion_comp_adjoinBot_op hc X h

include hc in
/-- **Every map of quasicategories preserves the colimit of a split augmented simplicial object**
(HA Remark 4.7.2.4): the image under `G : C ⟶ D` of the colimit cocone of
`TauCeti.AugmentedSimplexCategory.isColimit_map_inclusion_comp_adjoinBot_op` is a colimit cocone. -/
theorem isColimit_map_map_inclusion_comp_adjoinBot_op [D.Quasicategory]
    {r : SSet.uliftFunctor.{u}.obj (nerve SimplexCategoryᵒᵖ) ⟶ C}
    (h : 𝟙 _ ≫ SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot).op) ≫ X = r)
    (G : C ⟶ D) {s : SSet.uliftFunctor.{u}.obj (nerve SimplexCategoryᵒᵖ) ⟶ D}
    (h' : 𝟙 _ ≫ r ≫ G = s) :
    coslice.IsColimit s
      ((coslice.map (𝟙 _) G h').app _ ((coslice.map (𝟙 _) X h).app _ c)) := by
  rw [← NatTrans.comp_app_apply, coslice.map_comp_map_eq h h' (Category.id_comp _) rfl
    (by simp [← h', ← h])]
  exact isColimit_map_inclusion_comp_adjoinBot_op (X ≫ G) hc _

/-- The augmentation object of a split augmented simplicial object, the value of
`X : nerve BotPreservingᵒᵖ ⟶ C` at the augmentation index, is a colimit of its underlying simplicial
object. -/
theorem exists_isColimit_inclusion_comp_adjoinBot_op [C.Quasicategory] :
    ∃ c, (coslice.π _).app _ c = X.app _ ((nerve BotPreservingᵒᵖ).uliftFunctorObjEquiv (op ⦋0⦌)
        (nerveEquiv.symm (op (adjoinBot.obj .star)))) ∧
      coslice.IsColimit
        (SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot).op) ≫ X) c :=
  isTerminalVertex_uliftFunctorObjEquiv_adjoinBot_obj_star.exists_isColimit_of_isFinal
    isFinal_uliftFunctor_map_nerveMap_inclusion_comp_adjoinBot_op X

end Simplicial

section Cosimplicial

variable (X : SSet.uliftFunctor.{u}.obj (nerve BotPreserving) ⟶ C)
  {c : (slice (SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot)))) _⦋0⦌}
  (hc : (slice.π _).app _ c =
    (nerve BotPreserving).uliftFunctorObjEquiv (op ⦋0⦌) (nerveEquiv.symm (adjoinBot.obj .star)))

include hc in
/-- **A split coaugmented cosimplicial object is a limit diagram**. Let `X` be a map from the nerve
of `BotPreserving` to a quasicategory `C`. The image under `X` of a cone over the inclusion of the
cosimplicial indices, with cone point the coaugmentation index, is a limit cone over the
cosimplicial object underlying `X`. -/
theorem isLimit_map_inclusion_comp_adjoinBot [C.Quasicategory]
    {r : SSet.uliftFunctor.{u}.obj (nerve SimplexCategory) ⟶ C}
    (h : 𝟙 _ ≫ SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot)) ≫ X = r) :
    slice.IsLimit r ((slice.map (𝟙 _) X h).app _ c) :=
  isInitialVertex_uliftFunctorObjEquiv_adjoinBot_obj_star.isLimit_map_of_isFinal_op
    isFinal_opFunctor_map_uliftFunctor_map_nerveMap_inclusion_comp_adjoinBot hc X h

include hc in
/-- **Every map of quasicategories preserves the limit of a split coaugmented cosimplicial
object**: the image under `G : C ⟶ D` of the limit cone of
`TauCeti.AugmentedSimplexCategory.isLimit_map_inclusion_comp_adjoinBot` is a limit cone. -/
theorem isLimit_map_map_inclusion_comp_adjoinBot [D.Quasicategory]
    {r : SSet.uliftFunctor.{u}.obj (nerve SimplexCategory) ⟶ C}
    (h : 𝟙 _ ≫ SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot)) ≫ X = r)
    (G : C ⟶ D) {s : SSet.uliftFunctor.{u}.obj (nerve SimplexCategory) ⟶ D}
    (h' : 𝟙 _ ≫ r ≫ G = s) :
    slice.IsLimit s ((slice.map (𝟙 _) G h').app _ ((slice.map (𝟙 _) X h).app _ c)) := by
  rw [← NatTrans.comp_app_apply, slice.map_comp]
  simpa using isLimit_map_inclusion_comp_adjoinBot (X ≫ G) hc (r := s) (by simp [← h', ← h])

/-- The coaugmentation object of a split coaugmented cosimplicial object, the value of
`X : nerve BotPreserving ⟶ C` at the coaugmentation index, is a limit of its underlying cosimplicial
object. -/
theorem exists_isLimit_inclusion_comp_adjoinBot [C.Quasicategory] :
    ∃ c, (slice.π _).app _ c = X.app _ ((nerve BotPreserving).uliftFunctorObjEquiv (op ⦋0⦌)
        (nerveEquiv.symm (adjoinBot.obj .star))) ∧
      slice.IsLimit (SSet.uliftFunctor.{u}.map (nerveMap (inclusion ⋙ adjoinBot)) ≫ X) c :=
  isInitialVertex_uliftFunctorObjEquiv_adjoinBot_obj_star.exists_isLimit_of_isFinal_op
    isFinal_opFunctor_map_uliftFunctor_map_nerveMap_inclusion_comp_adjoinBot X

end Cosimplicial

end TauCeti.AugmentedSimplexCategory
