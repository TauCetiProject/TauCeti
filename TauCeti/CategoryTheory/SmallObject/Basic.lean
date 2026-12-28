/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SmallObject.Basic

import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# The functorial factorization of the small object argument

Let `I` be a class of morphisms that permits the small object argument.

* `MorphismProperty.llpRlpFactorizationData`: the named functorial small-object factorization,
  with characterizations of its middle-object functor and its two factors.
* `SmallObject.hasColimitsOfSize_of_isCardinalForSmallObjectArgument`: the ambient category has all
  small colimits.
-/

public section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace SmallObject

/-- A category with a class of morphisms that permits the small object argument has all small
colimits, since the construction requires pushouts and coproducts. -/
lemma hasColimitsOfSize_of_isCardinalForSmallObjectArgument (I : MorphismProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    [I.IsCardinalForSmallObjectArgument κ] :
    HasColimitsOfSize.{w, w} C := by
  have := hasPushouts I κ
  have := hasCoproducts I κ
  have : HasFiniteCoproducts C := hasFiniteCoproducts_of_hasCoproducts.{w} C
  have := hasCoequalizers_of_hasPushouts_and_binary_coproducts (C := C)
  exact has_colimits_of_hasCoequalizers_and_coproducts

end SmallObject

namespace MorphismProperty

variable (I : MorphismProperty C)

section LlpRlpFactorizationData

variable [HasSmallObjectArgument.{w} I]

attribute [local instance] smallObjectκ_isRegular

/-- The functorial factorization given by the small object argument for a class `I` of morphisms
that permits it, using the regular cardinal chosen by Mathlib's `HasSmallObjectArgument`. In a
locally presentable category every small class permits the small object argument. The prefix
`llpRlp` denotes the left lifting class `I.rlp.llp`. -/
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
