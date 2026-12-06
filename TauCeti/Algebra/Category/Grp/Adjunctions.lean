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
morphism `AddCommGrpCat.freeDesc`, the functorial action `AddCommGrpCat.free_map_apply`,
composition and naturality lemmas (`free_map_comp_freeDesc`, `freeDesc_comp`,
`freeDesc_naturality`), and `@[ext]` extensionality `AddCommGrpCat.free_hom_ext` for morphisms
out of `AddCommGrpCat.free.obj X`, mirroring `ModuleCat.freeMk`, `ModuleCat.freeDesc`, and
`ModuleCat.free_hom_ext`.

## Main definitions and results

* `AddCommGrpCat.freeMk`: constructor for generators in `AddCommGrpCat.free.obj X`.
* `AddCommGrpCat.free_hom_ext`: two morphisms `AddCommGrpCat.free.obj X ⟶ A` are equal if they
  agree on every generator `freeMk x`.
* `AddCommGrpCat.freeDesc`, `AddCommGrpCat.freeDesc_apply`: the morphism
  `AddCommGrpCat.free.obj X ⟶ A` induced by a function `X → A`.
* `AddCommGrpCat.free_map_apply`: `AddCommGrpCat.free.map f (freeMk x) = freeMk (f x)`.
* `AddCommGrpCat.free_map_comp_freeDesc`, `AddCommGrpCat.freeDesc_comp`,
  `AddCommGrpCat.freeDesc_add`, `AddCommGrpCat.freeDesc_naturality`,
  `AddCommGrpCat.free_natTrans_ext`: composition, additivity, naturality, and
  natural-transformation extensionality laws for `freeDesc`.
-/

public section

open CategoryTheory

namespace AddCommGrpCat

universe u v w

/-- Constructor for generators in the free abelian group `AddCommGrpCat.free.obj X`. -/
noncomputable def freeMk {X : Type u} (x : X) : AddCommGrpCat.free.obj X :=
  FreeAddCommGroup.of x

/-- `freeMk x` equals `FreeAddCommGroup.of x` in `AddCommGrpCat.free.obj X`. -/
theorem freeMk_eq_of {X : Type u} (x : X) : freeMk x = FreeAddCommGroup.of x := by
  rfl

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
theorem freeDesc_apply {X : Type u} {A : AddCommGrpCat.{u}} (f : X → A) (x : X) :
    freeDesc f (freeMk x) = f x :=
  FreeAddCommGroup.lift_apply_of f x

/-- `AddCommGrpCat.free.map f` sends a generator `freeMk x` to `freeMk (f x)`. -/
theorem free_map_apply {X Y : Type u} (f : X ⟶ Y) (x : X) :
    free.map f (freeMk x) = freeMk (f x) :=
  FreeAddCommGroup.map_of_apply x

/-- Precomposing `freeDesc g` with `free.map f` equals `freeDesc (g ∘ f)`. -/
@[reassoc]
theorem free_map_comp_freeDesc {X Y : Type u} {A : AddCommGrpCat.{u}} (f : X ⟶ Y) (g : Y → A) :
    free.map f ≫ freeDesc g = freeDesc (g ∘ f) := by
  ext x
  simp only [AddCommGrpCat.comp_apply, free_map_apply, freeDesc_apply, Function.comp_apply]

/-- Postcomposing `freeDesc g` with a morphism `h` equals `freeDesc (h ∘ g)`. -/
@[simp, reassoc]
theorem freeDesc_comp {X : Type u} {A B : AddCommGrpCat.{u}} (g : X → A) (h : A ⟶ B) :
    freeDesc g ≫ h = freeDesc (h ∘ g) := by
  ext x
  simp only [AddCommGrpCat.comp_apply, freeDesc_apply, Function.comp_apply]

/-- `freeDesc` is additive in the map on generators. -/
theorem freeDesc_add {X : Type u} {A : AddCommGrpCat.{u}} (f g : X → A) :
    freeDesc (f + g) = freeDesc f + freeDesc g := by
  ext x
  simp only [Pi.add_apply, hom_add_apply, freeDesc_apply]

/-- Naturality of a family of morphisms `freeDesc (g c)` out of `F ⋙ free` into a functor `H`. -/
theorem freeDesc_naturality {C : Type v} [Category.{w} C] {F : C ⥤ Type u}
    {H : C ⥤ AddCommGrpCat.{u}} (g : ∀ c, F.obj c → H.obj c) {c c' : C} (f : c ⟶ c')
    (h : ∀ x, g c' (F.map f x) = H.map f (g c x)) :
    (F ⋙ free).map f ≫ freeDesc (g c') = freeDesc (g c) ≫ H.map f := by
  simp only [Functor.comp_map, free_map_comp_freeDesc, freeDesc_comp]
  exact congrArg freeDesc (funext h)

/-- Two natural transformations out of `F ⋙ AddCommGrpCat.free` are equal if their components
agree on every generator `freeMk x`. -/
theorem free_natTrans_ext {C : Type v} [Category.{w} C] {F : C ⥤ Type u}
    {H : C ⥤ AddCommGrpCat.{u}} {α β : F ⋙ free ⟶ H}
    (h : ∀ (c : C) (x : F.obj c), α.app c (freeMk x) = β.app c (freeMk x)) : α = β :=
  NatTrans.ext (funext fun c ↦ free_hom_ext (h c))

end AddCommGrpCat
