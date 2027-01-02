/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Local smallness of products of categories

A product of locally small categories over a small index type is locally small
(`CategoryTheory.Pi.locallySmall`).
-/

public section

namespace CategoryTheory

universe w

/-- A product of locally small categories over a small index type is locally small. -/
instance Pi.locallySmall {I : Type*} [Small.{w} I] {C : I → Type*} [∀ i, Category* (C i)]
    [∀ i, LocallySmall.{w} (C i)] : LocallySmall.{w} (∀ i, C i) :=
  ⟨fun X Y ↦ small_Pi fun i ↦ X i ⟶ Y i⟩

end CategoryTheory
