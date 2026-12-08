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

A locally `κ`-presentable category `C` has all small limits. The inclusion of the full
subcategory of `κ`-presentable objects is dense, and that subcategory is essentially small,
so `C`, which has all small colimits, is a reflective subcategory of the category of presheaves
on a small model of its `κ`-presentable objects, and inherits limits from it.

## Main results

* `CategoryTheory.IsCardinalLocallyPresentable.hasLimitsOfSize`: a locally `κ`-presentable
  category has all small limits.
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

/-- A locally `κ`-presentable category has all small limits. -/
theorem IsCardinalLocallyPresentable.hasLimitsOfSize (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] : HasLimitsOfSize.{w, w} C :=
  Functor.IsDense.hasLimitsOfSize
    ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
      (isCardinalPresentable C κ).ι)

/-- A locally presentable category has all small limits. -/
instance hasLimitsOfSize_of_isLocallyPresentable [IsLocallyPresentable.{w} C] :
    HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact IsCardinalLocallyPresentable.hasLimitsOfSize κ

/-- A locally presentable category has finite limits. -/
instance hasFiniteLimits_of_isLocallyPresentable [IsLocallyPresentable.{w} C] :
    HasFiniteLimits C :=
  hasFiniteLimits_of_hasLimitsOfSize.{w, w} C

end CategoryTheory
