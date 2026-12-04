/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions

/-!
# Generators, descent, and extensionality for free abelian groups in `AddCommGrpCat`

This file provides the generator constructor `AddCommGrpCat.freeMk`, the universal-property
morphism `AddCommGrpCat.freeDesc`, the functorial action `AddCommGrpCat.free_map_apply`, and
`@[ext]` extensionality `AddCommGrpCat.free_hom_ext` for morphisms out of
`AddCommGrpCat.free.obj X`, mirroring `ModuleCat.freeMk`, `ModuleCat.freeDesc`, and
`ModuleCat.free_hom_ext`.

## Main definitions and results

* `AddCommGrpCat.freeMk`: constructor for generators in `AddCommGrpCat.free.obj X`.
* `AddCommGrpCat.free_hom_ext`: two morphisms `AddCommGrpCat.free.obj X ⟶ A` are equal if they
  agree on every generator `freeMk x`.
* `AddCommGrpCat.freeDesc`, `AddCommGrpCat.freeDesc_apply`: the morphism
  `AddCommGrpCat.free.obj X ⟶ A` induced by a function `X → A`.
* `AddCommGrpCat.free_map_apply`: `AddCommGrpCat.free.map f (freeMk x) = freeMk (f x)`.
-/

public section

open CategoryTheory

namespace AddCommGrpCat

universe u

/-- Constructor for generators in the free abelian group `AddCommGrpCat.free.obj X`. -/
noncomputable def freeMk {X : Type u} (x : X) : AddCommGrpCat.free.obj X :=
  FreeAddCommGroup.of x

/-- Two morphisms out of `AddCommGrpCat.free.obj X` are equal if they agree on every generator
`freeMk x`. -/
@[ext 1200]
theorem free_hom_ext {X : Type u} {A : AddCommGrpCat.{u}} {f g : AddCommGrpCat.free.obj X ⟶ A}
    (h : ∀ x : X, f (freeMk x) = g (freeMk x)) : f = g :=
  AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ h)

/-- The morphism of abelian groups `AddCommGrpCat.free.obj X ⟶ A` corresponding to a function
`f : X → A`. -/
noncomputable def freeDesc {X : Type u} {A : AddCommGrpCat.{u}} (f : X → A) :
    AddCommGrpCat.free.obj X ⟶ A :=
  ofHom (FreeAddCommGroup.lift f)

/-- Evaluating `freeDesc f` on a generator `freeMk x` gives `f x`. -/
@[simp]
theorem freeDesc_apply {X : Type u} {A : AddCommGrpCat.{u}} (f : X → A) (x : X) :
    freeDesc f (freeMk x) = f x :=
  FreeAddCommGroup.lift_apply_of f x

/-- `AddCommGrpCat.free.map f` sends a generator `freeMk x` to `freeMk (f x)`. -/
@[simp]
theorem free_map_apply {X Y : Type u} (f : X ⟶ Y) (x : X) :
    free.map f (freeMk x) = freeMk (f x) :=
  FreeAddCommGroup.map_of_apply x

end AddCommGrpCat
