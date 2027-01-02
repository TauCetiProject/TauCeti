/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Algebra.Category.EquivariantModuleCat.Abelian

/-!
# Equivariant modules as representations over the integers

Let a monoid `Γ` act on a ring `A` by ring endomorphisms. The action of `Γ` on an equivariant
`A`-module is semilinear over `A` and linear over `ℤ`. So the underlying additive group is a
representation of `Γ` over `ℤ`.

## Main definitions

* `TauCeti.EquivariantModuleCat.forgetToRep`: the functor from equivariant modules to
  representations of `Γ` over `ℤ`. It is additive and preserves monomorphisms and epimorphisms.
-/

public section

open CategoryTheory

namespace TauCeti.EquivariantModuleCat

universe v u w

variable (A : Type u) (Γ : Type w) [Ring A] [Monoid Γ] [MulSemiringAction Γ A]

/-- The underlying additive group of an equivariant module, as a representation of `Γ` over `ℤ`. It
forgets the scalar action of `A`. -/
@[expose] def forgetToRep : EquivariantModuleCat.{v} A Γ ⥤ Rep.{v} ℤ Γ where
  obj M := Rep.ofDistribMulAction ℤ Γ M
  map f := Rep.ofHom ⟨f.hom.toAddMonoidHom.toIntLinearMap, fun g ↦ LinearMap.ext (f.comm g)⟩

/-- The functor to representations over `ℤ` keeps the additive group and the action. -/
theorem forgetToRep_obj (M : EquivariantModuleCat.{v} A Γ) :
    (forgetToRep A Γ).obj M = Rep.ofDistribMulAction ℤ Γ M :=
  (rfl)

/-- The functor to representations over `ℤ` keeps the underlying function of a morphism. -/
@[simp]
theorem forgetToRep_map_hom_apply {M N : EquivariantModuleCat.{v} A Γ} (f : M ⟶ N) (m : M) :
    ((forgetToRep A Γ).map f).hom m = f.hom m :=
  (rfl)

/-- The functor to representations over `ℤ` is additive. -/
instance : (forgetToRep.{v} A Γ).Additive where

/-- The functor to representations over `ℤ` preserves monomorphisms. -/
instance : (forgetToRep.{v} A Γ).PreservesMonomorphisms where
  preserves f _ := (Rep.mono_iff_injective _).2 ((mono_iff_injective f).1 inferInstance)

/-- The functor to representations over `ℤ` preserves epimorphisms. -/
instance : (forgetToRep.{v} A Γ).PreservesEpimorphisms where
  preserves f _ := (Rep.epi_iff_surjective _).2 ((epi_iff_surjective f).1 inferInstance)

end TauCeti.EquivariantModuleCat
