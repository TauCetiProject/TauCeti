/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Presentable.Basic

import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Accessibility of the domain functor of an arrow category

If `C` has `κ`-filtered colimits, then the domain functor `Arrow C ⥤ C` is `κ`-accessible. The
codomain functor is a left adjoint (`Arrow.isLeftAdjoint_rightFunc`), hence `κ`-accessible for every
`C`.
-/

public section

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- If `C` has `κ`-filtered colimits, the domain functor of `Arrow C` is `κ`-accessible. Mathlib's
instance assumes that `C` is a `κ`-accessible category. -/
instance Arrow.isCardinalAccessible_leftFunc (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits C κ] : (Arrow.leftFunc : Arrow C ⥤ C).IsCardinalAccessible κ :=
  inferInstanceAs (Functor.IsCardinalAccessible.{w} (Comma.fst (𝟭 C) (𝟭 C)) κ)

end CategoryTheory
