/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The category of weak modules of a vertex algebra

For a formal vertex algebra `A` over a commutative ring `R`, the weak `A`-modules and the
linear maps intertwining every mode form an `R`-linear category `A.WeakModuleCat`. Its
morphisms wrap `FormalVertexAxioms.WeakModule.Hom`, following the conventions of `ModuleCat`.

## Main definitions

* `TauCeti.FormalVertexAxioms.WeakModuleCat`: the category of weak modules, with its
  preadditive and `R`-linear structures.
* The forgetful functor `forget₂ A.WeakModuleCat (ModuleCat R)`, which is faithful and
  `R`-linear.

The forgetful functor to types reflects isomorphisms, so the isomorphisms are the bijective
morphisms, by `CategoryTheory.ConcreteCategory.isIso_iff_bijective`.
-/

public section

noncomputable section

open CategoryTheory

universe w u v

namespace TauCeti.FormalVertexAxioms

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- The category of weak modules of a formal vertex algebra, with all-mode morphisms. -/
structure WeakModuleCat (A : FormalVertexAxioms R V) where
  /-- Bundle a weak module. -/
  of ::
  /-- The underlying type. -/
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module R carrier]
  /-- The weak-module structure. -/
  weakModule : A.WeakModule carrier

namespace WeakModuleCat

attribute [instance] isAddCommGroup isModule

variable {A : FormalVertexAxioms R V}

instance : CoeSort (WeakModuleCat.{w} A) (Type w) := ⟨carrier⟩

attribute [coe] carrier

/-- Morphisms of bundled weak modules. -/
structure Hom (M N : WeakModuleCat.{w} A) where
  /-- The underlying weak-module morphism. -/
  hom' : WeakModule.Hom M.weakModule N.weakModule

instance : Category (WeakModuleCat.{w} A) where
  Hom M N := Hom M N
  id M := ⟨WeakModule.Hom.id M.weakModule⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory (WeakModuleCat.{w} A)
    (fun M N ↦ WeakModule.Hom M.weakModule N.weakModule) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply {M} x := WeakModule.Hom.id_apply M.weakModule x
  comp_apply f g x := WeakModule.Hom.comp_apply g.hom' f.hom' x

/-- The weak-module morphism underlying a categorical morphism. -/
abbrev Hom.hom {M N : WeakModuleCat.{w} A} (f : Hom M N) :
    WeakModule.Hom M.weakModule N.weakModule :=
  ConcreteCategory.hom (C := WeakModuleCat A) f

section ofHom

variable {M N P : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- A weak-module morphism, as a morphism in the category of weak modules. -/
abbrev ofHom (f : WeakModule.Hom B C) : of M B ⟶ of N C :=
  ConcreteCategory.ofHom (C := WeakModuleCat A) f

/-- Bundling the identity gives the categorical identity. -/
@[simp]
theorem ofHom_id : ofHom (WeakModule.Hom.id B) = 𝟙 (of M B) := (rfl)

/-- Bundling a composition gives the categorical composition. -/
@[simp]
theorem ofHom_comp (f : WeakModule.Hom B C) (g : WeakModule.Hom C D) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := (rfl)

end ofHom

variable {M N P : WeakModuleCat.{w} A}

/-- The categorical identity has the identity underlying morphism. -/
@[simp]
theorem hom_id : (𝟙 M : M ⟶ M).hom = WeakModule.Hom.id M.weakModule := (rfl)

/-- Categorical composition is composition of the underlying morphisms. -/
@[simp]
theorem hom_comp (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-! ### Linear structure -/

instance : AddCommGroup (M ⟶ N) := fast_instance% ConcreteCategory.homEquiv.addCommGroup

instance : Module R (M ⟶ N) := fast_instance% ConcreteCategory.homEquiv.addEquiv.module R

/-- The zero morphism has zero underlying morphism. -/
@[simp]
theorem hom_zero : (0 : M ⟶ N).hom = 0 := (rfl)

/-- The underlying morphism of a sum is the sum of the underlying morphisms. -/
@[simp]
theorem hom_add (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := (rfl)

/-- The underlying morphism of a negative is the negative of the underlying morphism. -/
@[simp]
theorem hom_neg (f : M ⟶ N) : (-f).hom = -f.hom := (rfl)

/-- The underlying morphism of a difference is the difference of the underlying morphisms. -/
@[simp]
theorem hom_sub (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := (rfl)

/-- The underlying morphism of a scalar multiple is the scalar multiple. -/
@[simp]
theorem hom_smul (r : R) (f : M ⟶ N) : (r • f).hom = r • f.hom := (rfl)

section ofHomLinear

variable {M N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {B : A.WeakModule M} {C : A.WeakModule N}

/-- Bundling the zero morphism gives the categorical zero morphism. -/
@[simp]
theorem ofHom_zero : ofHom (0 : WeakModule.Hom B C) = 0 := (rfl)

/-- Bundling a sum of morphisms gives the categorical sum. -/
@[simp]
theorem ofHom_add (f g : WeakModule.Hom B C) :
    ofHom (f + g) = ofHom f + ofHom g := (rfl)

/-- Bundling a negated morphism gives the categorical negation. -/
@[simp]
theorem ofHom_neg (f : WeakModule.Hom B C) :
    ofHom (-f) = -ofHom f := (rfl)

/-- Bundling a difference of morphisms gives the categorical difference. -/
@[simp]
theorem ofHom_sub (f g : WeakModule.Hom B C) :
    ofHom (f - g) = ofHom f - ofHom g := (rfl)

/-- Bundling a scalar multiple of a morphism gives the categorical scalar multiple. -/
@[simp]
theorem ofHom_smul (r : R) (f : WeakModule.Hom B C) :
    ofHom (r • f) = r • ofHom f := (rfl)

end ofHomLinear

instance : Preadditive (WeakModuleCat.{w} A) where

instance : Linear R (WeakModuleCat.{w} A) where

/-! ### The forgetful functor to modules -/

instance : HasForget₂ (WeakModuleCat.{w} A) (ModuleCat.{w} R) where
  forget₂.obj M := ModuleCat.of R M
  forget₂.map f := ModuleCat.ofHom f.hom.toLinearMap

/-- The forgetful functor sends a weak module to its underlying module. -/
@[simp]
theorem forget₂_obj (M : WeakModuleCat.{w} A) :
    (forget₂ (WeakModuleCat A) (ModuleCat R)).obj M = ModuleCat.of R M := (rfl)

/-- The forgetful functor sends a morphism to its underlying linear map. -/
@[simp]
theorem forget₂_map (f : M ⟶ N) :
    (forget₂ (WeakModuleCat A) (ModuleCat R)).map f = ModuleCat.ofHom f.hom.toLinearMap := (rfl)

instance : (forget₂ (WeakModuleCat.{w} A) (ModuleCat.{w} R)).Additive where

instance : (forget₂ (WeakModuleCat.{w} A) (ModuleCat.{w} R)).Linear R where

/-! ### Isomorphisms -/

/-- A bijective morphism of weak modules is an isomorphism, so that
`ConcreteCategory.isIso_iff_bijective` applies. -/
instance : (forget (WeakModuleCat.{w} A)).ReflectsIsomorphisms where
  reflects f _ := by
    let e := LinearEquiv.ofBijective f.hom.toLinearMap ((isIso_iff_bijective _).1 ‹_›)
    have he : e.toLinearMap = f.hom.toLinearMap := by
      ext x
      simp only [e, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply]
    exact ⟨ofHom (f.hom.symmOfLinearEquiv e he),
      ConcreteCategory.ext (f.hom.symmOfLinearEquiv_comp e he),
      ConcreteCategory.ext (f.hom.comp_symmOfLinearEquiv e he)⟩

end WeakModuleCat

end TauCeti.FormalVertexAxioms
