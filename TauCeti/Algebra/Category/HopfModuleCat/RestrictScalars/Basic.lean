/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.Basic

/-!
# Restriction of scalars for modules over a `k`-algebra

Let `k` be a field and `g : H → H'` a map of `k`-algebras. Mathlib's restriction of scalars along
`g` is a `k`-linear functor from all `H'`-modules to all `H`-modules. This file states it for
`HopfModuleCat`, the category of modules which carries the tensor product over `k`.

## Main definitions

* `TauCeti.HopfModuleCat.restrictScalars`: the functor.
* `TauCeti.HopfModuleCat.restrictScalarsEquiv`: the `k`-linear identification of the restriction of
  `M` with `M`.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u v v'

namespace HopfModuleCat

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H] {H' : Type v'} [Ring H']
  [Algebra k H'] (g : H →ₐ[k] H')

/-- Restriction of scalars along a map `g : H → H'` of `k`-algebras. -/
def restrictScalars : HopfModuleCat k H' ⥤ HopfModuleCat k H :=
  ModuleCat.restrictScalars g.toRingHom

/-- The `k`-linear identification of the restriction of `M` with `M`. -/
def restrictScalarsEquiv (M : HopfModuleCat k H') : (restrictScalars g).obj M ≃ₗ[k] M :=
  (ModuleCat.restrictScalarsComp'App (algebraMap k H) g.toRingHom (algebraMap k H')
    g.comp_algebraMap.symm M).symm.toLinearEquiv

/-- An element `x` of `H` acts on the restriction of `M` as `g x`. -/
@[simp]
theorem restrictScalarsEquiv_smul (M : HopfModuleCat k H') (x : H)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g M (x • m) = g x • restrictScalarsEquiv g M m :=
  -- `restrictScalarsEquiv` is the identity on the common carrier by definition.
  ModuleCat.restrictScalars.smul_def g.toRingHom x m

/-- Restriction of scalars keeps the underlying function of a morphism. -/
@[simp]
theorem restrictScalarsEquiv_map {M N : HopfModuleCat k H'} (f : M ⟶ N)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g N (((restrictScalars g).map f).hom m) =
      f.hom (restrictScalarsEquiv g M m) :=
  -- `restrictScalarsEquiv` is the identity on the common carrier by definition.
  ModuleCat.restrictScalars.map_apply g.toRingHom f m

instance : (restrictScalars g).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars g.toRingHom).Additive

instance : (restrictScalars g).Faithful :=
  inferInstanceAs (ModuleCat.restrictScalars g.toRingHom).Faithful

instance : (restrictScalars g).Linear k :=
  inferInstanceAs ((ModuleCat.restrictScalars g.toRingHom).Linear k)

end HopfModuleCat

end TauCeti
