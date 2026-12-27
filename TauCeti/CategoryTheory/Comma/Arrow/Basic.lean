/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Presentable.Basic

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Presentable.Comma
import TauCeti.CategoryTheory.Comma.Arrow.StageColimits

/-!
# Basic structure on arrow categories

Arrow categories inherit local smallness and colimits of a given size from their base category. The
codomain functor is a left adjoint, so it preserves all colimits; the domain functor preserves
`κ`-filtered colimits as soon as the base category has them.
-/

public section

universe w w' v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- Arrow categories inherit local smallness from the base category. -/
instance Arrow.locallySmall [LocallySmall.{w} C] : LocallySmall.{w} (Arrow C) :=
  inferInstanceAs (LocallySmall.{w} (Comma (𝟭 C) (𝟭 C)))

/-- Arrow categories inherit colimits of a given size, computed pointwise. -/
noncomputable instance Arrow.hasColimitsOfSize [HasColimitsOfSize.{w, w'} C] :
    HasColimitsOfSize.{w, w'} (Arrow C) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- If `C` has `κ`-filtered colimits, the domain functor of `Arrow C` is `κ`-accessible. Mathlib's
instance assumes that `C` is a `κ`-accessible category. -/
instance Arrow.isCardinalAccessible_leftFunc (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits C κ] : (Arrow.leftFunc : Arrow C ⥤ C).IsCardinalAccessible κ :=
  inferInstanceAs (Functor.IsCardinalAccessible.{w} (Comma.fst (𝟭 C) (𝟭 C)) κ)

/-- The codomain functor of `Arrow C` is a left adjoint: its right adjoint sends an object to its
identity. -/
instance Arrow.isLeftAdjoint_rightFunc : (Arrow.rightFunc : Arrow C ⥤ C).IsLeftAdjoint :=
  TauCeti.rightFuncIdentityArrowAdjunction.isLeftAdjoint

/-- The codomain functor of `Arrow C` is `κ`-accessible, since it is a left adjoint. Mathlib's
instance assumes that `C` is a `κ`-accessible category. -/
instance Arrow.isCardinalAccessible_rightFunc (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (Arrow.rightFunc : Arrow C ⥤ C).IsCardinalAccessible κ where
  preservesColimitOfShape _ _ _ := inferInstance

end CategoryTheory
