/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Basic structure on arrow categories

Arrow categories inherit local smallness and colimits of a given size from their base category.
-/

public section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- Arrow categories inherit local smallness from the base category. -/
instance Arrow.locallySmall [LocallySmall.{w} C] : LocallySmall.{w} (Arrow C) :=
  inferInstanceAs (LocallySmall.{w} (Comma (𝟭 C) (𝟭 C)))

/-- Arrow categories inherit `w`-sized colimits pointwise. -/
noncomputable instance Arrow.hasColimitsOfSize [HasColimitsOfSize.{w, w} C] :
    HasColimitsOfSize.{w, w} (Arrow C) :=
  ⟨fun _ _ ↦ inferInstance⟩

end CategoryTheory
