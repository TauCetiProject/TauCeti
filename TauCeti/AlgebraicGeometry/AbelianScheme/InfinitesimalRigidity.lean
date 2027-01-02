/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import TauCeti.AlgebraicGeometry.AbelianScheme.GlobalSections
import TauCeti.AlgebraicGeometry.Rigidity.SurjectiveBaseChange

/-!
# Infinitesimal rigidity of abelian scheme homomorphisms

Restriction along a surjective base change `T ⟶ S` is injective on homomorphisms of abelian schemes
over an arbitrary scheme `S`. In particular, the Hom functor of two abelian schemes is formally
unramified, since nilpotent thickenings are surjective.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

/-- Pullback along a surjective morphism `i : T ⟶ S` is injective on homomorphisms of abelian
schemes over `S`. This gives uniqueness of a homomorphism lifting across a nilpotent thickening with
fixed source and target. -/
theorem baseChangeFunctor_map_injective {S T : Scheme.{u}} (i : T ⟶ S) [Surjective i]
    {A B : AbelianScheme S} : Function.Injective ((baseChangeFunctor i).map : (A ⟶ B) → _) := by
  intro f g h
  apply toOverHom_injective
  refine eq_of_forall_pullback_map_eq_of_isIso_app (fun _ : Unit ↦ i)
    ((Set.iUnion_const _).trans i.surjective.range_eq) (fun V ↦ A.isIso_app V) η[A.toOver] ?_
    fun _ ↦ ?_
  · rw [one_hom, one_hom]
  · rw [← toOverHom_baseChangeFunctor_map, ← toOverHom_baseChangeFunctor_map, h]

end TauCeti.AlgebraicGeometry.AbelianScheme
