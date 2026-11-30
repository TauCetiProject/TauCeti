/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Mayer–Vietoris exactness for preorder functors

For a functor `F : P ⥤ AddCommGrpCat` from a preorder `P` and a commutative square
`a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c` in `P`, this file defines the Mayer–Vietoris exactness predicate
`TauCeti.IsMayerVietorisExact F l₁ l₂ h₁ h₂`, asserting exactness of the short sequence
`0 → F a → F b₁ × F b₂ → F c → 0`.

## Main definitions

* `TauCeti.IsMayerVietorisExact`: exactness of `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
  `F : P ⥤ AddCommGrpCat` from a preorder.

## Provenance

Adapted from `New.Variety.IsMayerVietorisExact` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open CategoryTheory

/-- Exactness of the Mayer–Vietoris sequence `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
`F : P ⥤ AddCommGrpCat` from a preorder `P` and `a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c`. -/
structure IsMayerVietorisExact {P : Type*} [Preorder P] (F : P ⥤ AddCommGrpCat) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) : Prop where
  /-- Injectivity on the left: an element vanishing in `F b₁` and `F b₂` is zero. -/
  eq_zero (f : F.obj a) (hf₁ : F.map l₁.hom f = 0) (hf₂ : F.map l₂.hom f = 0) : f = 0
  /-- Exactness in the middle: compatible elements of `F b₁` and `F b₂` come from `F a`. -/
  exists_glue (x : F.obj b₁) (y : F.obj b₂) (hxy : F.map h₁.hom x = F.map h₂.hom y) :
    ∃ f : F.obj a, F.map l₁.hom f = x ∧ F.map l₂.hom f = y
  /-- Surjectivity on the right: every element of `F c` is a difference. -/
  exists_eq_sub (z : F.obj c) :
    ∃ (x : F.obj b₁) (y : F.obj b₂), z = F.map h₁.hom x - F.map h₂.hom y

end TauCeti
