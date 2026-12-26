/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule

/-!
# Group-algebra bases of representations equivalent to free ones

Mathlib's `Representation.freeAsModuleBasis` is the `k[G]`-basis of the module of the free
representation `Representation.free k G ι`. This file evaluates its vectors and coordinates, and
transports it along an equivalence `e` of the free representation with a representation `ρ`: the
module of `ρ` is then free over `k[G]`, with basis `Representation.Equiv.asModuleBasis e` indexed by
`ι`.

## Main definitions

* `Representation.Equiv.asModuleBasis`: the `k[G]`-basis of `ρ.asModule` given by an equivalence of
  the free representation on `ι` with `ρ`.

## Main results

* `Representation.Equiv.asModuleEquiv_asModuleBasis`: the basis vector at `i` is the image under `e`
  of the generator `single i (single 1 1)`.
* `Representation.Equiv.asModuleBasis_repr_apply`: the coordinates of a vector are the components of
  its image under `e.symm`.
-/

public section

namespace Representation

variable {k G V ι : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V}

/-- The vector of `Representation.freeAsModuleBasis` at `i` is the generator
`single i (single 1 1)` of the free representation. -/
theorem asModuleEquiv_freeAsModuleBasis (i : ι) :
    (free k G ι).asModuleEquiv (freeAsModuleBasis k G ι i) =
      Finsupp.single i (MonoidAlgebra.single 1 1) :=
  -- `freeAsModuleBasis` is the standard basis of `ι →₀ k[G]`, read through `asModuleEquiv`, which
  -- is the identity on the vectors; the unit of `k[G]` is `single 1 1` by definition.
  (rfl)

/-- The coordinates of a vector in `Representation.freeAsModuleBasis` are its components in
`ι →₀ k[G]`. -/
@[simp]
theorem freeAsModuleBasis_repr_apply (x : (free k G ι).asModule) :
    (freeAsModuleBasis k G ι).repr x = (free k G ι).asModuleEquiv x :=
  -- The coordinate map is the inverse of `finsuppLEquivFreeAsModule`, which is defined as the
  -- inverse of `asModuleEquiv`.
  (rfl)

/-- **The module of a representation equivalent to a free one is free.** An equivalence `e` of the
free representation on `ι` with `ρ` gives a `k[G]`-basis of `ρ.asModule` indexed by `ι`, whose
vector at `i` is the image under `e` of the generator `single i (single 1 1)`. -/
noncomputable def Equiv.asModuleBasis (e : (free k G ι).Equiv ρ) :
    Module.Basis ι (MonoidAlgebra k G) ρ.asModule :=
  (freeAsModuleBasis k G ι).map (TauCeti.Representation.asModuleLinearEquivOfEquiv e)

/-- The vector of `Representation.Equiv.asModuleBasis e` at `i` is the image under `e` of the
generator `single i (single 1 1)`. -/
theorem Equiv.asModuleEquiv_asModuleBasis (e : (free k G ι).Equiv ρ) (i : ι) :
    ρ.asModuleEquiv (e.asModuleBasis i) = e (Finsupp.single i (MonoidAlgebra.single 1 1)) := by
  rw [asModuleBasis, Module.Basis.map_apply,
    TauCeti.Representation.asModuleLinearEquivOfEquiv_apply, LinearEquiv.apply_symm_apply,
    asModuleEquiv_freeAsModuleBasis]

/-- The coordinates of a vector in `Representation.Equiv.asModuleBasis e` are the components of its
image under `e.symm`. -/
@[simp]
theorem Equiv.asModuleBasis_repr_apply (e : (free k G ι).Equiv ρ) (x : ρ.asModule) :
    e.asModuleBasis.repr x = e.symm (ρ.asModuleEquiv x) := by
  rw [asModuleBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    TauCeti.Representation.asModuleLinearEquivOfEquiv_symm_apply, freeAsModuleBasis_repr_apply,
    LinearEquiv.apply_symm_apply]

end Representation
