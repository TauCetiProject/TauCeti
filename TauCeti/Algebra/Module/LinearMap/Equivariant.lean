/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Equivariant linear maps

Given semirings `R` and `A`, an `A`-linear map `f : M →ₗ[A] N` is `H`-equivariant for scalar
actions of a type `H` on `M` and `N` when `f (h • m) = h • f m` for all `h : H` and `m : M`.
When `H` acts distributively on `N` and commutes with the `R`-action on `N`, these maps form an
`R`-submodule `TauCeti.equivariantLinearMaps R H A M N` of `M →ₗ[A] N`.

An endomorphism `f` of `M` is the same as an action of the free monoid `Multiplicative ℕ` on one
generator, `powersHom (Module.End R M) f`. A map is equivariant for two such actions as soon as it
intertwines the two endomorphisms.

## Main definitions

* `TauCeti.equivariantLinearMaps`: the `R`-submodule of `M →ₗ[A] N` consisting of
  `H`-equivariant `A`-linear maps.

## Main results

* `TauCeti.mem_equivariantLinearMaps`: characterization of membership in
  `TauCeti.equivariantLinearMaps` by `∀ (h : H) (m : M), f (h • m) = h • f m`.
* `LinearMap.comp_powersHom`: a map intertwining two endomorphisms intertwines the actions of
  `Multiplicative ℕ` which they generate.
-/

public section

/-- A semilinear map intertwining the endomorphisms `f` and `g` intertwines the actions of the free
monoid `Multiplicative ℕ` through the powers of `f` and of `g`. -/
theorem LinearMap.comp_powersHom {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module S N] {σ : R →+* S} {φ : M →ₛₗ[σ] N}
    {f : Module.End R M} {g : Module.End S N} (h : φ.comp f = g.comp φ) (n : Multiplicative ℕ) :
    φ.comp (powersHom _ f n) = (powersHom _ g n).comp φ := by
  simpa only [powersHom_apply] using (Module.End.commute_pow_left_of_commute h.symm n.toAdd).symm

namespace TauCeti

section

variable {R H A M N : Type*}
  [Semiring R] [Semiring A]
  [AddCommMonoid M] [Module A M] [SMul H M]
  [AddCommMonoid N] [Module R N] [Module A N] [SMulCommClass A R N]
  [DistribSMul H N] [SMulCommClass R H N]

variable (R H A M N) in
/-- The `R`-submodule of `M →ₗ[A] N` consisting of `H`-equivariant `A`-linear maps. -/
def equivariantLinearMaps : Submodule R (M →ₗ[A] N) where
  carrier := { f : M →ₗ[A] N | ∀ (h : H) (m : M), f (h • m) = h • f m }
  zero_mem' _ _ := by simp
  add_mem' hf hg h m := by simp [hf h m, hg h m, smul_add]
  smul_mem' r _ hf h m := by simp [hf h m, smul_comm r h]

/-- Membership in `TauCeti.equivariantLinearMaps` is commutation with the `H`-action. -/
@[simp]
theorem mem_equivariantLinearMaps (f : M →ₗ[A] N) :
    f ∈ equivariantLinearMaps R H A M N ↔ ∀ (h : H) (m : M), f (h • m) = h • f m :=
  Iff.rfl

end

end TauCeti
