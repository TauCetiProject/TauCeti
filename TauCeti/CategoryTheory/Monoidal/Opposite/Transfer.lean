/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Transfer of properties to the monoidal opposite

The monoidal opposite `Cᴹᵒᵖ` is equivalent to `C` as a category, by `MonoidalOpposite.mopEquiv`.
This file records that the functors `mopFunctor C` and `unmopFunctor C` are equivalences, and what
they transfer:

* if `C` has colimits of shape `J`, then so has `Cᴹᵒᵖ`;
* if the tensor product of `C` preserves colimits of shape `J` in one variable, then the tensor
  product of `Cᴹᵒᵖ` preserves them in the other variable;
* if `X` is finitely presentable in `C`, then `mop X` is finitely presentable in `Cᴹᵒᵖ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

universe w v v₁ u u₁

namespace CategoryTheory.MonoidalOpposite

variable {C : Type u₁} [Category.{v₁} C]

/-- The functor `mopFunctor C : C ⥤ Cᴹᵒᵖ` is an equivalence. -/
instance : (mopFunctor C).IsEquivalence :=
  (mopEquiv C).isEquivalence_functor

/-- The functor `unmopFunctor C : Cᴹᵒᵖ ⥤ C` is an equivalence. -/
instance : (unmopFunctor C).IsEquivalence :=
  (mopEquiv C).isEquivalence_inverse

/-- The monoidal opposite of a finitely presentable object is finitely presentable. -/
instance isFinitelyPresentable_mop (X : C) [IsFinitelyPresentable.{w} X] :
    IsFinitelyPresentable.{w} (mop X) :=
  -- The object `mop X` is the image of `X` under the equivalence `mopFunctor C`.
  inferInstanceAs (IsFinitelyPresentable.{w} ((mopFunctor C).obj X))

variable {J : Type u} [Category.{v} J]

/-- The monoidal opposite has the colimits of the category. -/
instance hasColimitsOfShape [HasColimitsOfShape J C] : HasColimitsOfShape J Cᴹᵒᵖ :=
  Adjunction.hasColimitsOfShape_of_equivalence (unmopFunctor C)

variable [MonoidalCategory C] (X : Cᴹᵒᵖ)

/-- Tensoring on the left in `Cᴹᵒᵖ` is tensoring on the right in `C`, so it preserves the same
colimits. -/
instance preservesColimitsOfShape_tensorLeft [PreservesColimitsOfShape J (tensorRight (unmop X))] :
    PreservesColimitsOfShape J (tensorLeft X) :=
  preservesColimitsOfShape_of_natIso (tensorLeftIso X).symm

/-- Tensoring on the right in `Cᴹᵒᵖ` is tensoring on the left in `C`, so it preserves the same
colimits. -/
instance preservesColimitsOfShape_tensorRight [PreservesColimitsOfShape J (tensorLeft (unmop X))] :
    PreservesColimitsOfShape J (tensorRight X) :=
  preservesColimitsOfShape_of_natIso (tensorRightIso X).symm

end CategoryTheory.MonoidalOpposite
