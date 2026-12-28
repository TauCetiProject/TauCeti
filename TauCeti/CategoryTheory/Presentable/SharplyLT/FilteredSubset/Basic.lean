/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.SharplyLT.Basic

/-!
# Small filtered subsets of a partially ordered type

For regular cardinals `κ₁` and `κ₂`, Mathlib's
`Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J` is the property of a subset of a
partially ordered type `J` of being `κ₁`-filtered and of cardinality `< κ₂`. This file gives the
two basic examples: the subsets `{j}`, and `{j, j'}` for `j ≤ j'`. These subsets cover `J` and its
order relation.

Mathlib has the same constructions as private declarations in
`Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean`, by Joël Riou, from which they are
adapted.
-/

public section

universe w

namespace Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT

open CategoryTheory

variable {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]
  {J : Type w} [PartialOrder J]

/-- The subset `{j}`, which is `κ₁`-filtered and of cardinality `< κ₂`. -/
abbrev singleton (j : J) : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨{j}, by
    let : OrderTop ({j} : Set J) := { top := ⟨j, by simp⟩, le_top := by simp }
    exact isCardinalFiltered_of_hasTerminal _ _,
    hasCardinalLT_of_finite _ _ (Fact.out : κ₂.IsRegular).aleph0_le⟩

/-- The subset `{j, j'}` for `j ≤ j'`, which is `κ₁`-filtered and of cardinality `< κ₂`. -/
abbrev pair {j j' : J} (h : j ≤ j') : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨{j, j'}, by
    let : OrderTop ({j, j'} : Set J) := { top := ⟨j', by simp⟩, le_top := by aesop }
    exact isCardinalFiltered_of_hasTerminal _ _,
    hasCardinalLT_of_finite _ _ (Fact.out : κ₂.IsRegular).aleph0_le⟩

/-- The subset `{j}` is contained in `{j, j'}`. -/
lemma le_pair {j j' : J} (h : j ≤ j') :
    singleton (κ₁ := κ₁) (κ₂ := κ₂) j ≤ pair h := by
  simp

/-- The subset `{j'}` is contained in `{j, j'}`. -/
lemma le_pair' {j j' : J} (h : j ≤ j') :
    singleton (κ₁ := κ₁) (κ₂ := κ₂) j' ≤ pair h := by
  simp

end Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT
