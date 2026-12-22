/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Basic

/-!
# Restriction of scalars for finite-dimensional modules

Let `k` be a field and `g : H → H'` a map of `k`-algebras. Restriction of scalars along `g` is a
functor from the finite-dimensional `H'`-modules to the finite-dimensional `H`-modules.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.restrictScalars`: the functor.
* `TauCeti.FiniteHopfModuleCat.restrictScalarsEquiv`: the `k`-linear identification of the
  restriction of `M` with `M`.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u v v'

namespace FiniteHopfModuleCat

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H] {H' : Type v'} [Ring H']
  [Algebra k H'] (g : H →ₐ[k] H')

/-- The restriction of scalars of a module to `k` does not change under restriction along `g`. -/
private def restrictEquiv (M : FiniteHopfModuleCat k H') :
    (HopfModuleCat.forgetToModule k H).obj
      ((ModuleCat.restrictScalars (g : H →+* H')).obj M.obj) ≃ₗ[k] M :=
  { AddEquiv.refl M with
    map_smul' := fun a m => congrArg (fun c : H' => c • (show M from m)) (g.commutes a) }

/-- Restriction of scalars along a map `g : H → H'` of `k`-algebras, on finite-dimensional
modules. -/
def restrictScalars : FiniteHopfModuleCat k H' ⥤ FiniteHopfModuleCat k H where
  obj M := ⟨(ModuleCat.restrictScalars (g : H →+* H')).obj M.obj,
    Module.Finite.equiv (restrictEquiv g M).symm⟩
  map f := ObjectProperty.homMk ((ModuleCat.restrictScalars (g : H →+* H')).map f.hom)

/-- The `k`-linear identification of the restriction of `M` with `M`. -/
def restrictScalarsEquiv (M : FiniteHopfModuleCat k H') : (restrictScalars g).obj M ≃ₗ[k] M :=
  restrictEquiv g M

/-- An element `x` of `H` acts on the restriction of `M` as `g x`. -/
@[simp]
theorem restrictScalarsEquiv_smul (M : FiniteHopfModuleCat k H') (x : H)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g M (x • m) = g x • restrictScalarsEquiv g M m := (rfl)

/-- Restriction of scalars keeps the underlying function of a morphism. -/
@[simp]
theorem restrictScalarsEquiv_map {M N : FiniteHopfModuleCat k H'} (f : M ⟶ N)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g N (((restrictScalars g).map f).hom.hom m) =
      f.hom.hom (restrictScalarsEquiv g M m) := (rfl)

instance : (restrictScalars g).Additive where

instance : (restrictScalars g).Linear k where
  map_smul {M N} f a := by
    ext m
    apply (restrictScalarsEquiv g N).injective
    rw [restrictScalarsEquiv_map]
    exact ((restrictScalarsEquiv g N).map_smul a _).symm

instance : (restrictScalars g).Faithful where
  map_injective {M N f f'} h := by
    ext m
    obtain ⟨m, rfl⟩ := (restrictScalarsEquiv g M).surjective m
    rw [← restrictScalarsEquiv_map, h, restrictScalarsEquiv_map]

end FiniteHopfModuleCat

end TauCeti
