/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1

/-!
# Extensionality of 1-cocycles of presheaves of groups

Mathlib's `CategoryTheory.PresheafOfGroups.OneCocycle` is the structure of `1`-cocycles of a
presheaf of groups on a family of objects. This file shows that such a cocycle is determined by its
values (`CategoryTheory.PresheafOfGroups.OneCocycle.ext`).
-/

public section

universe t w v u

namespace CategoryTheory.PresheafOfGroups

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{w}} {I : Type t} {U : I → C}

/-- Two `1`-cocycles are equal if they have the same values. -/
@[ext]
lemma OneCocycle.ext {γ γ' : OneCocycle G U}
    (h : ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j), γ.ev i j a b = γ'.ev i j a b) :
    γ = γ' := by
  cases γ
  cases γ'
  congr
  ext i j T a b
  exact h i j a b

end CategoryTheory.PresheafOfGroups
