/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Rigidity.SurjectiveBaseChange

/-!
# Infinitesimal rigidity of abelian scheme homomorphisms

Restriction to a surjective base change is injective on homomorphisms out of an abelian
scheme whose regular functions are pulled back from the base.

Over a locally Noetherian base `S`, the regular-functions condition holds for every base change
of an abelian scheme: for every morphism `T ⟶ S`, regular functions on `A_T` over an open `V` of
`T` are pulled back uniquely from `V` (`AbelianScheme.isIso_app_baseChange`). This is the
statement that `𝒪_T ⟶ (π_T)_* 𝒪_{A_T}` is an isomorphism for every `T ⟶ S`, here proved over a
locally Noetherian base. Hence restriction to a surjective base change is injective on
homomorphisms out of any abelian scheme pulled back from a locally Noetherian base, for instance
from an abelian variety over a field
(`AbelianScheme.baseChangeFunctor_map_injective_of_isLocallyNoetherian`). In particular, the Hom
functor of two abelian varieties is formally unramified, since nilpotent thickenings are
surjective.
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
  refine i.eq_of_pullback_map_eq_of_isIso_app hA η[A.toOver] ?_ ?_
  · rw [one_hom, one_hom]
  · rw [← toOverHom_baseChangeFunctor_map, ← toOverHom_baseChangeFunctor_map, h]

/-- **Regular functions on every base change of an abelian scheme.** Let `A` be an abelian
scheme over a locally Noetherian scheme `S`. For every morphism `g : T ⟶ S`, from any scheme `T`,
the structure morphism of the base change `A_T` induces isomorphisms `Γ(T, V) ≅ Γ(A_T, π_T⁻¹ V)`
for all opens `V` of `T`. -/
theorem isIso_app_baseChange {S T : Scheme.{u}} [IsLocallyNoetherian S] (A : AbelianScheme S)
    (g : T ⟶ S) (V : T.Opens) : IsIso ((A.baseChange g).toOver.hom.app V) :=
  Scheme.Hom.isIso_app_pullback_snd_of_flat_of_geometricallyReduced_of_geometricallyConnected
    A.toOver.hom g V

/-- For an abelian scheme `A` over a locally Noetherian scheme `S₀` and any morphism
`q : S ⟶ S₀`, restriction along any surjective morphism `T ⟶ S` is injective on homomorphisms
from the base change `A_S` to an abelian scheme over `S`. This gives uniqueness of a
homomorphism lifting across a nilpotent thickening with fixed source and target, when the source
over the thicker base is pulled back from a locally Noetherian scheme, for instance from a
field. -/
theorem baseChangeFunctor_map_injective_of_isLocallyNoetherian {S₀ S T : Scheme.{u}}
    [IsLocallyNoetherian S₀] (A : AbelianScheme S₀) (q : S ⟶ S₀) (i : T ⟶ S) [Surjective i]
    {B : AbelianScheme S} :
    Function.Injective ((baseChangeFunctor i).map : (A.baseChange q ⟶ B) → _) :=
  (A.baseChange q).baseChangeFunctor_map_injective_of_isIso_app i fun V ↦
    A.isIso_app_baseChange q V

end TauCeti.AlgebraicGeometry.AbelianScheme
