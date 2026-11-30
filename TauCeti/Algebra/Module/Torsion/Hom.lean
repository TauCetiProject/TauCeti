/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.Torsion.Pi

/-!
# Torsion-freeness of bundled homomorphisms

Additive monoid homomorphisms `A →+ B` into a torsion-free `R`-module `B` form a torsion-free
`R`-module under the pointwise scalar action (`TauCeti.AddMonoidHom.instModuleIsTorsionFree`),
since evaluation embeds `A →+ B` `R`-linearly into `A → B`.

For the same reason, additive monoid homomorphisms and semilinear maps into an additive monoid
with unique division by nonzero natural numbers have unique division
(`TauCeti.AddMonoidHom.instHasUniqueDiv`, `TauCeti.LinearMap.instHasUniqueDiv`). In particular
the endomorphisms of a module that is torsion-free as an abelian group form a ring that is
torsion-free as an abelian group.
-/

public section

namespace TauCeti.AddMonoidHom

/-- Additive monoid homomorphisms into a torsion-free module form a torsion-free module. -/
instance instModuleIsTorsionFree {R A B : Type*} [Semiring R] [AddMonoid A] [AddCommMonoid B]
    [Module R B] [Module.IsTorsionFree R B] : Module.IsTorsionFree R (A →+ B) :=
  (DFunLike.coe_injective (F := A →+ B)).moduleIsTorsionFree DFunLike.coe fun _ _ ↦ rfl

/-- Additive monoid homomorphisms into an additive monoid with unique division by nonzero natural
numbers have unique division, since they are determined by their values. -/
instance instHasUniqueDiv {A B : Type*} [AddMonoid A] [AddCommMonoid B] [HasUniqueDiv B] :
    HasUniqueDiv (A →+ B) :=
  ⟨fun _ hn _ _ h ↦ AddMonoidHom.ext fun a ↦
    nsmul_right_injective hn (by simpa using DFunLike.congr_fun h a)⟩

end TauCeti.AddMonoidHom

namespace TauCeti.LinearMap

/-- Semilinear maps into an additive monoid with unique division by nonzero natural numbers have
unique division, since they are determined by their values. -/
instance instHasUniqueDiv {R S M N : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] [HasUniqueDiv N] :
    HasUniqueDiv (M →ₛₗ[σ] N) :=
  ⟨fun _ hn _ _ h ↦ LinearMap.ext fun m ↦
    nsmul_right_injective hn (by simpa using LinearMap.congr_fun h m)⟩

end TauCeti.LinearMap
