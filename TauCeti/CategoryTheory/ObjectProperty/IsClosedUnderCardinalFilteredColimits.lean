/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits

/-!
# Closure under filtered colimits for two cardinals

For regular cardinals `κ₁ ≤ κ`, every `κ`-filtered category is `κ₁`-filtered. So an object property
closed under `κ₁`-filtered colimits is closed under `κ`-filtered colimits.
-/

public section

universe w

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C]

/-- An object property closed under `κ₁`-filtered colimits is closed under `κ`-filtered colimits
for every regular cardinal `κ ≥ κ₁`. -/
lemma IsClosedUnderCardinalFilteredColimits.of_le (P : ObjectProperty C) {κ₁ κ : Cardinal.{w}}
    [Fact κ₁.IsRegular] [Fact κ.IsRegular] [P.IsClosedUnderCardinalFilteredColimits κ₁]
    (h : κ₁ ≤ κ) : P.IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have : IsCardinalFiltered J κ₁ := .of_le J h
    exact isCardinalClosedUnderColimitsOfShape P κ₁ J

end CategoryTheory.ObjectProperty
