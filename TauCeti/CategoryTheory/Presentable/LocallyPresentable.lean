/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Dense
import TauCeti.CategoryTheory.Functor.KanExtension.Dense

/-!
# Locally presentable categories are complete

A `κ`-accessible category `C` with all small colimits (for instance a locally `κ`-presentable
category) has all small limits. The inclusion of the full subcategory of `κ`-presentable
objects is dense, and that subcategory is essentially small, so `C` is a reflective
subcategory of the category of presheaves on a small model of its `κ`-presentable objects,
and inherits limits from it.

## Main results

* `CategoryTheory.IsCardinalAccessibleCategory.hasLimitsOfSize`: a `κ`-accessible category with
  all small colimits, in particular a locally `κ`-presentable category, has all small limits.
* `CategoryTheory.IsAccessibleCategory.hasLimitsOfSize`: the same for an accessible category with
  all small colimits, without a choice of `κ`.
* `CategoryTheory.hasLimitsOfSize_of_isLocallyPresentable`: the same for a locally presentable
  category, as an instance.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Math. Soc.
  Lecture Note Series 189, Cambridge Univ. Press (1994), Corollary 1.28.
-/

public section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- A `κ`-accessible category with all small colimits has all small limits. In particular, a
locally `κ`-presentable category has all small limits. -/
theorem IsCardinalAccessibleCategory.hasLimitsOfSize (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [HasColimitsOfSize.{w, w} C] :
    HasLimitsOfSize.{w, w} C :=
  Functor.IsDense.hasLimitsOfSize
    ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
      (isCardinalPresentable C κ).ι)

/-- An accessible category with all small colimits has all small limits. -/
theorem IsAccessibleCategory.hasLimitsOfSize (C : Type u) [Category.{v} C]
    [IsAccessibleCategory.{w} C] [HasColimitsOfSize.{w, w} C] : HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  exact IsCardinalAccessibleCategory.hasLimitsOfSize κ

/-- A locally presentable category has all small limits. -/
instance hasLimitsOfSize_of_isLocallyPresentable [IsLocallyPresentable.{w} C] :
    HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact IsCardinalAccessibleCategory.hasLimitsOfSize κ

/-- A locally presentable category has finite limits. -/
instance hasFiniteLimits_of_isLocallyPresentable [IsLocallyPresentable.{w} C] :
    HasFiniteLimits C :=
  hasFiniteLimits_of_hasLimitsOfSize.{w, w} C

end CategoryTheory
