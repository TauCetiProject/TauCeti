/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import TauCeti.AlgebraicTopology.SimplexCategory.Truncated
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FilteredColimit
import TauCeti.CategoryTheory.FinCategory.Constructions
import TauCeti.CategoryTheory.Presentable.Presheaf

/-!
# `Cat` is locally finitely presentable

The category of small categories is locally finitely presentable, and a category with finitely many
objects and finitely many morphisms is a finitely presentable object of it. Among the latter are
the empty category, the point, the discrete category on two objects, the arrow, the parallel pair
and the walking isomorphism.

Both results come from presheaf categories. The nerve is fully faithful, has a left adjoint and
preserves filtered colimits, so local finite presentability passes from simplicial sets to `Cat`.
A category is also the image of its 2-truncated nerve under the left adjoint of the 2-truncated
nerve functor. For a finite category this truncated nerve is a presheaf with finite values on a
finite category, hence finitely presentable.

## Main results

* `CategoryTheory.Cat.isLocallyFinitelyPresentable`: `Cat` is locally finitely presentable.
* `CategoryTheory.Cat.isFinitelyPresentable_of_finCategory`: a finite category is finitely
  presentable in `Cat`.
-/

public section

universe v

namespace CategoryTheory.Cat

open Limits

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The category of small categories is locally finitely presentable. -/
instance isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{v} Cat.{v, v} :=
  have : nerveFunctor.{v, v}.IsCardinalAccessible Cardinal.aleph0.{v} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
  nerveAdjunction.isCardinalLocallyPresentable Cardinal.aleph0.{v}

/-- The 2-truncated nerve functor preserves filtered colimits. -/
private instance isCardinalAccessible_nerveFunctor₂ :
    Nerve.nerveFunctor₂.{v, v}.IsCardinalAccessible Cardinal.aleph0.{v} :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2
    { preserves_filtered_colimits _ _ _ := by
        -- The 2-truncated nerve is the nerve followed by restriction to a full subcategory.
        unfold Nerve.nerveFunctor₂ SSet.truncation SimplicialObject.truncation
        infer_instance }

/-- A category with finitely many objects and finitely many morphisms is finitely presentable
in the category of small categories. -/
instance isFinitelyPresentable_of_finCategory (C : Type v) [SmallCategory C] [FinCategory C] :
    IsFinitelyPresentable.{v} (Cat.of C) := by
  have (X : (SimplexCategory.Truncated 2)ᵒᵖ) :
      Finite ((Nerve.nerveFunctor₂.obj (Cat.of C)).obj X) :=
    -- By definition, the `n`-simplices of the nerve are the functors from `Fin (n + 1)`.
    inferInstanceAs (Finite (Fin (X.unop.obj.len + 1) ⥤ C))
  have := Presheaf.isFinitelyPresentable_of_finite.{0, v} (Nerve.nerveFunctor₂.obj (Cat.of C))
  have : IsCardinalPresentable
      ((Nerve.nerveFunctor₂ ⋙ SSet.Truncated.hoFunctor₂).obj (Cat.of C)) Cardinal.aleph0.{v} :=
    SSet.Truncated.nerve₂Adj.isCardinalPresentable_leftAdjoint_obj _ _
  -- The counit is an isomorphism because the 2-truncated nerve functor is fully faithful.
  exact isCardinalPresentable_of_iso (asIso (SSet.Truncated.nerve₂Adj.counit.app (Cat.of C))) _

end CategoryTheory.Cat
