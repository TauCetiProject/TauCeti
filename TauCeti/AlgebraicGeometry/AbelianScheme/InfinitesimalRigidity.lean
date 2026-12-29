/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Rigidity.SurjectiveBaseChange

/-!
# Infinitesimal rigidity of abelian scheme homomorphisms

Restriction to a surjective base change is injective on homomorphisms out of an abelian
scheme whose regular functions are pulled back from the base. For an abelian scheme obtained
from an abelian variety over a field, the regular-functions condition holds over every test
scheme by flat base change over the field. In particular, the Hom functor of two abelian
varieties is formally unramified, since nilpotent thickenings are surjective.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

/-- Pullback along a surjective morphism is injective on homomorphisms out of an abelian
scheme whose regular functions over affine opens are pulled back uniquely from the base. -/
theorem baseChangeFunctor_map_injective_of_isIso_app {S T : Scheme.{u}}
    (A : AbelianScheme S) (i : T ⟶ S) [Surjective i] {B : AbelianScheme S}
    (hA : ∀ V : S.affineOpens, IsIso (A.toOver.hom.app V)) :
    Function.Injective ((baseChangeFunctor i).map : (A ⟶ B) → _) := by
  intro f g h
  apply toOverHom_injective
  refine Scheme.Hom.eq_of_forall_pullback_map_eq_of_isIso_app (fun _ : Unit ↦ i)
    ((Set.iUnion_const _).trans i.surjective.range_eq) hA η[A.toOver] ?_ fun _ ↦ ?_
  · rw [one_hom, one_hom]
  · rw [← toOverHom_baseChangeFunctor_map, ← toOverHom_baseChangeFunctor_map, h]

/-- For a constant abelian scheme over any test scheme over a field, restriction to any
surjective base change is injective on homomorphisms to an abelian scheme. This gives uniqueness
of a homomorphism lifting across a nilpotent thickening with fixed source and target, when the
source over the thicker base is constant. -/
theorem baseChangeFunctor_map_injective_of_field {K : Type u} [Field K]
    (A : AbelianScheme (Spec (.of K))) {S T : Scheme.{u}}
    (q : S ⟶ Spec (.of K)) (i : T ⟶ S) [Surjective i] {B : AbelianScheme S} :
    Function.Injective ((baseChangeFunctor i).map : (A.baseChange q ⟶ B) → _) := by
  exact (A.baseChange q).baseChangeFunctor_map_injective_of_isIso_app i fun V ↦
    isIso_app_pullback_snd_of_flat A.toOver.hom q
      (fun U ↦ A.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral U) V

end TauCeti.AlgebraicGeometry.AbelianScheme
