/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

/-!
# The small object argument in locally presentable categories

Mathlib's small object argument (`CategoryTheory.MorphismProperty.HasSmallObjectArgument`)
requires a regular cardinal `κ` for which the functors `Hom(A, -)`, for `A` the source of a
morphism of `I`, commute with the colimits of the `κ`-indexed chains built during the
construction. This file shows that the condition is automatic once the sources are presentable.

* `MorphismProperty.isCardinalForSmallObjectArgument_of_isCardinalPresentable`: if the sources of
  the morphisms of a small class `I` are `κ`-presentable, then `κ` is suitable for the small
  object argument for `I`.
* `MorphismProperty.hasSmallObjectArgument_of_isPresentable`: in a locally small category with
  small colimits, a small class of morphisms with presentable sources permits the small object
  argument.
* `MorphismProperty.hasSmallObjectArgument_of_isLocallyPresentable`: in a locally presentable
  category, every small class of morphisms permits the small object argument.

Combined with the instance `MorphismProperty.isWeakFactorizationSystem_llp` for `P = I.rlp` (in
`TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem`), every small class `I` in a
locally presentable category generates a weak factorization system `(I.rlp.llp, I.rlp)`, whose
left class consists of the retracts of transfinite compositions of pushouts of coproducts of
morphisms of `I` (`MorphismProperty.llp_rlp_of_hasSmallObjectArgument`).
Likewise, for an adjunction `F ⊣ G` whose left adjoint `F` lands in a locally presentable category,
`CategoryTheory.Adjunction.isWeakFactorizationSystem_llp_rlp_inverseImage` applies to every small
class `I`: the pair right-transferred along `G` is a weak factorization system.

## References

* J. Lurie, *Higher topos theory*, Annals of Mathematics Studies 170, Princeton University Press,
  2009, Proposition A.1.2.5.
* T. Beke, *Sheafifiable homotopy model categories*, Math. Proc. Cambridge Philos. Soc. 129
  (2000), 447–475, Proposition 1.3.
-/

public section

universe w v u

namespace CategoryTheory

open Limits

namespace MorphismProperty

variable {C : Type u} [Category.{v} C] (I : MorphismProperty C)

/-- If the sources of the morphisms of a `w`-small class `I` are `κ`-presentable, then the regular
cardinal `κ` is suitable for the small object argument for `I`, provided that `C` is locally
`w`-small and has the colimits used by the construction. -/
lemma isCardinalForSmallObjectArgument_of_isCardinalPresentable (κ : Cardinal.{w})
    [Fact κ.IsRegular] [OrderBot κ.ord.ToType] [IsSmall.{w} I] [LocallySmall.{w} C]
    [HasPushouts C] [HasCoproducts.{w} C] [HasIterationOfShape κ.ord.ToType C]
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsCardinalPresentable A κ) :
    IsCardinalForSmallObjectArgument I κ where
  preservesColimit {A _ _ _} i hi _ _ := by
    have := hI i hi
    have := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
    infer_instance

/-- In a locally `w`-small category with `w`-small colimits, a `w`-small class of morphisms whose
sources are presentable permits the small object argument. -/
theorem hasSmallObjectArgument_of_isPresentable [IsSmall.{w} I] [LocallySmall.{w} C]
    [HasColimitsOfSize.{w, w} C]
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsPresentable.{w} A) :
    HasSmallObjectArgument.{w} I := by
  -- As in Mathlib’s CategoryTheory.ObjectProperty.le_isCardinalPresentable, choose a common
  -- regular bound. The witness follows Mathlib’s small object argument for generating
  -- monomorphisms in Grothendieck abelian categories.
  -- Index the regular bounds directly by the small set of arrows in I.
  choose κ hκ hIκ using fun f : I.toSet ↦ (hI f.val.hom f.property).exists_cardinal
  obtain ⟨κ', hκ', hlt⟩ := Cardinal.SharplyLT.exists_of_small κ
  have : Nonempty κ'.ord.ToType := Cardinal.nonempty_ord_toType hκ'.out.ne_zero
  have := WellFoundedLT.toOrderBot κ'.ord.ToType
  refine ⟨κ', inferInstance, inferInstance,
    isCardinalForSmallObjectArgument_of_isCardinalPresentable I κ' fun A B i hi ↦ ?_⟩
  have : IsCardinalPresentable A (κ ⟨Arrow.mk i, hi⟩) := hIκ ⟨Arrow.mk i, hi⟩
  exact isCardinalPresentable_of_le A (hlt ⟨Arrow.mk i, hi⟩).le

/-- In a locally presentable category, every small class of morphisms permits the small object
argument. -/
instance hasSmallObjectArgument_of_isLocallyPresentable [IsLocallyPresentable.{w} C]
    [IsSmall.{w} I] : HasSmallObjectArgument.{w} I :=
  hasSmallObjectArgument_of_isPresentable I fun _ _ _ _ ↦ inferInstance

end MorphismProperty

end CategoryTheory
