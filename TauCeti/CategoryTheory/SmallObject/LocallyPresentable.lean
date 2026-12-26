/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic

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
* `MorphismProperty.llpRlpFactorizationData`: the named functorial small-object factorization,
  with characterizations of its middle-object functor and its two factors.

Combined with the instance `MorphismProperty.isWeakFactorizationSystem_llp_rlp` (in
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
  -- The choice of cardinal follows Mathlib's
  -- `CategoryTheory.ObjectProperty.le_isCardinalPresentable`, and the construction of the witness
  -- follows Mathlib's `HasSmallObjectArgument` instance for
  -- `IsGrothendieckAbelian.generatingMonomorphisms` in Grothendieck abelian categories.
  obtain ⟨ι, A, B, f, rfl⟩ := (isSmall_iff_eq_ofHoms.{w} I).1 inferInstance
  -- Choose a regular cardinal for each source, then a regular cardinal above all of them.
  choose κ hκ hA using fun i ↦ (hI (f i) ⟨i⟩).exists_cardinal
  obtain ⟨κ', hκ', hκκ'⟩ :=
    HasCardinalLT.exists_regular_cardinal_forall.{w} (fun i ↦ (κ i).ord.ToType)
  have : Fact κ'.IsRegular := ⟨hκ'⟩
  have : Nonempty κ'.ord.ToType := by simpa using hκ'.ne_zero
  let := WellFoundedLT.toOrderBot κ'.ord.ToType
  refine ⟨κ', inferInstance, inferInstance,
    isCardinalForSmallObjectArgument_of_isCardinalPresentable _ κ' ?_⟩
  rintro _ _ _ ⟨i⟩
  have hi := hκκ' i
  simp only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] at hi
  have := hA i
  exact isCardinalPresentable_of_le _ hi.le

/-- In a locally presentable category, every small class of morphisms permits the small object
argument. -/
instance hasSmallObjectArgument_of_isLocallyPresentable [IsLocallyPresentable.{w} C]
    [IsSmall.{w} I] : HasSmallObjectArgument.{w} I :=
  hasSmallObjectArgument_of_isPresentable I fun _ _ _ _ ↦ inferInstance

section LlpRlpFactorizationData

variable [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]

local instance llpRlpFactorizationData_smallObjectκ_isRegular : Fact I.smallObjectκ.IsRegular :=
  HasSmallObjectArgument.exists_cardinal.choose_spec.choose

/-- The small-object functorial factorization of a small family `I` of morphisms in a locally
presentable category, using the regular cardinal chosen by Mathlib's `HasSmallObjectArgument`.
The prefix `llpRlp` denotes the left lifting class `I.rlp.llp`. -/
@[expose]
noncomputable def llpRlpFactorizationData : FunctorialFactorizationData I.rlp.llp I.rlp :=
  SmallObject.functorialFactorizationData I I.smallObjectκ

/-- The middle-object functor of the small-object factorization is the left projection of its
transfinite iteration. -/
@[simp]
lemma llpRlpFactorizationData_Z : (llpRlpFactorizationData I).Z =
    SmallObject.iteration I I.smallObjectκ ⋙ Arrow.leftFunc :=
  rfl

/-- The first factor of the small-object factorization is the iteration's natural inclusion. -/
@[simp]
lemma llpRlpFactorizationData_i_app (f : Arrow C) : (llpRlpFactorizationData I).i.app f =
    SmallObject.ιObj I I.smallObjectκ f.hom :=
  rfl

/-- The second factor of the small-object factorization is the iteration's projection. -/
@[simp]
lemma llpRlpFactorizationData_p_app (f : Arrow C) : (llpRlpFactorizationData I).p.app f =
    SmallObject.πObj I I.smallObjectκ f.hom :=
  rfl

end LlpRlpFactorizationData

end MorphismProperty

end CategoryTheory
