/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic
public import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# The small object argument in locally presentable categories

Let `C` be a cocomplete, locally small category and `I` a small class of morphisms of `C`. If the
sources of the morphisms in `I` are `κ`-presentable, then the regular cardinal `κ` is suitable for
the small object argument
(`CategoryTheory.MorphismProperty.isCardinalForSmallObjectArgument_of_isCardinalPresentable`). In
particular, `I` permits the small object argument as soon as the sources of its morphisms are
presentable (`CategoryTheory.MorphismProperty.hasSmallObjectArgument_of_isPresentable`).

In a locally presentable category every object is presentable. Hence every small class of
morphisms `I` permits the small object argument
(`CategoryTheory.MorphismProperty.hasSmallObjectArgument_of_isLocallyPresentable`), and
`(I.rlp.llp, I.rlp)` is a weak factorization system
(`CategoryTheory.MorphismProperty.isWeakFactorizationSystem_llp_rlp_of_isLocallyPresentable`). Its
left class consists of the retracts of transfinite compositions of pushouts of coproducts of
morphisms in `I`, by Mathlib's `MorphismProperty.llp_rlp_of_hasSmallObjectArgument`.

## References

* J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press,
  2009, Proposition A.1.2.5.
* T. Beke, *Sheafifiable homotopy model categories*, Math. Proc. Cambridge Philos. Soc. 129 (2000),
  447-475, Proposition 1.3.
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type u} [Category.{v} C] (I : MorphismProperty C) [IsSmall.{w} I]

section Cocomplete

variable [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]

/-- In a cocomplete, locally small category, a regular cardinal `κ` is suitable for the small
object argument applied to a small class of morphisms whose sources are `κ`-presentable. -/
lemma isCardinalForSmallObjectArgument_of_isCardinalPresentable (κ : Cardinal.{w})
    [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsCardinalPresentable A κ) :
    IsCardinalForSmallObjectArgument.{w} I κ where
  preservesColimit {A _ _ _} i hi _ _ := by
    have := hI i hi
    have := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
    infer_instance

/-- In a cocomplete, locally small category, a small class of morphisms whose sources are
presentable permits the small object argument. -/
theorem hasSmallObjectArgument_of_isPresentable
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsPresentable.{w} A) :
    HasSmallObjectArgument.{w} I := by
  choose κ hκ hIκ using fun f : I.toSet ↦ (hI f.val.hom f.property).exists_cardinal
  obtain ⟨κ', hκ', hlt⟩ :=
    HasCardinalLT.exists_regular_cardinal_forall.{w} fun f : I.toSet ↦ (κ f).ord.ToType
  have : Fact κ'.IsRegular := ⟨hκ'⟩
  have : Nonempty κ'.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ'.ord.ToType
  refine ⟨κ', inferInstance, inferInstance,
    isCardinalForSmallObjectArgument_of_isCardinalPresentable I κ' fun A B i hi ↦ ?_⟩
  have hle := hlt ⟨Arrow.mk i, hi⟩
  simp only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] at hle
  have : IsCardinalPresentable A (κ ⟨Arrow.mk i, hi⟩) := hIκ ⟨Arrow.mk i, hi⟩
  exact isCardinalPresentable_of_le A hle.le

end Cocomplete

variable [IsLocallyPresentable.{w} C]

/-- In a locally presentable category, every small class of morphisms permits the small object
argument. -/
instance hasSmallObjectArgument_of_isLocallyPresentable : HasSmallObjectArgument.{w} I :=
  hasSmallObjectArgument_of_isPresentable I fun _ _ _ _ ↦ inferInstance

/-- In a locally presentable category, every small class of morphisms `I` generates a weak
factorization system `(I.rlp.llp, I.rlp)`. -/
theorem isWeakFactorizationSystem_llp_rlp_of_isLocallyPresentable :
    IsWeakFactorizationSystem I.rlp.llp I.rlp :=
  have := hasSmallObjectArgument_of_isLocallyPresentable.{w} I
  isWeakFactorizationSystem_llp_rlp I

end CategoryTheory.MorphismProperty
