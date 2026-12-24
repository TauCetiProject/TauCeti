/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
import TauCeti.Algebra.MonoidAlgebra.CosetBasis

/-!
# Projective group-algebra modules: restriction to subgroups and to scalars

If the `k[G]`-module `ρ.asModule` of a representation is projective, then so is the
`k[H]`-module of its restriction `ρ.comp φ` along every injective group homomorphism `φ : H →* G`:
the group algebra `k[G]` is a free `k[H]`-module on a set of coset representatives
(`MonoidHom.mapDomainRingHom_moduleProjective_of_injective`), and the two `k[H]`-module structures
on `V` are identified by `Representation.linearEquivAsModuleComp`. Neither group need be finite.
The space `V` itself is then projective over `k`, because `k[G]` is free over `k`.

## Main results

* `Representation.moduleProjective_of_asModule`: the space of a projective representation is
  projective over the base.
* `Representation.moduleProjective_asModule_comp_of_injective`: restriction along an injective
  group homomorphism preserves projectivity of the group-algebra module.
* `Representation.moduleProjective_asModule_comp_subtype`: the instance for the restriction to a
  subgroup.
-/

public section

open scoped MonoidAlgebra

namespace Representation

/-- **The space of a projective representation is projective over the base**, because the monoid
algebra `k[G]` is free over `k`. -/
theorem moduleProjective_of_asModule {k G V : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) [Module.Projective k[G] ρ.asModule] :
    Module.Projective k V :=
  have : Module.Projective k ρ.asModule := .trans k k[G] ρ.asModule
  .of_equiv ρ.asModuleEquiv

variable {k G H V : Type*} [CommSemiring k] [Group G] [Group H] [AddCommMonoid V] [Module k V]

/-- **Restriction preserves projectivity.** If the `k[G]`-module of `ρ` is projective, then so is
the `k[H]`-module of its restriction `ρ.comp φ` along an injective group homomorphism
`φ : H →* G`: the group algebra `k[G]` is a free `k[H]`-module on a set of coset
representatives. -/
theorem moduleProjective_asModule_comp_of_injective (ρ : Representation k G V)
    [Module.Projective k[G] ρ.asModule] (φ : H →* G) (hφ : Function.Injective φ) :
    Module.Projective k[H] (asModule (ρ.comp φ)) := by
  let f : k[H] →+* k[G] := MonoidAlgebra.mapDomainRingHom k φ
  let _ : Module k[H] k[G] := f.toModule
  let _ : Module k[H] ρ.asModule := Module.compHom _ f
  have : IsScalarTower k[H] k[G] k[G] := ⟨fun r s t ↦ mul_assoc (f r) s t⟩
  have : IsScalarTower k[H] k[G] ρ.asModule := ⟨fun r s x ↦ mul_smul (f r) s x⟩
  have := φ.mapDomainRingHom_moduleProjective_of_injective (R := k) hφ
  have : Module.Projective k[H] ρ.asModule := .trans k[H] k[G] ρ.asModule
  exact .of_equiv (ρ.linearEquivAsModuleComp φ (fun _ _ ↦ rfl) (LinearEquiv.refl _ _))

/-- **Restriction to a subgroup preserves projectivity.** If the `k[G]`-module of `ρ` is
projective, then so is the `k[H]`-module of its restriction to a subgroup `H`. -/
instance moduleProjective_asModule_comp_subtype (ρ : Representation k G V)
    [Module.Projective k[G] ρ.asModule] (S : Subgroup G) :
    Module.Projective k[S] (asModule (ρ.comp S.subtype)) :=
  ρ.moduleProjective_asModule_comp_of_injective S.subtype S.subtype_injective

end Representation
