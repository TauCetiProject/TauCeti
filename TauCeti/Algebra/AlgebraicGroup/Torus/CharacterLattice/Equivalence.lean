/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.EssentialImage

/-!
# Tori and Galois lattices over arbitrary fields

The geometric character-lattice functor is an equivalence from coordinate Hopf algebras of
tori over any field to continuous integral Galois lattices. On the corresponding group
schemes this is the usual anti-equivalence. Fullness is inherited from the character functor of
groups of multiplicative type, and faithfulness and essential surjectivity are proved in the
imported files. In particular two tori are isomorphic exactly when their geometric character
lattices are.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Corollary 12.24.
-/

public section

open CategoryTheory

namespace TauCeti.TorusCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- Over any field, every equivariant morphism of character lattices is induced by
a morphism of torus coordinate Hopf algebras. -/
noncomputable instance characterLatticeFunctor_full :
    (characterLatticeFunctor (k := k)).Full :=
  Functor.Full.of_comp_faithful_iso characterLatticeFunctorCompιIso

/-- The character-lattice functor classifies tori over any field. Its variance here
is covariant because the source category consists of coordinate Hopf algebras. -/
noncomputable instance characterLatticeFunctor_isEquivalence :
    (characterLatticeFunctor (k := k)).IsEquivalence where

/-- **Two tori are isomorphic exactly when their geometric character lattices are**, as
representations of the absolute Galois group. -/
theorem nonempty_iso_iff_nonempty_equiv {S T : TorusCommHopfAlgCat k} :
    Nonempty (S ≅ T) ↔
      Nonempty ((CommHopfAlgCat.geometricCharacterRepresentation S.obj.obj).ρ.Equiv
        (CommHopfAlgCat.geometricCharacterRepresentation T.obj.obj).ρ) := by
  let eS := eqToIso (characterLatticeFunctor_obj_obj S)
  let eT := eqToIso (characterLatticeFunctor_obj_obj T)
  refine ⟨fun ⟨e⟩ ↦ ⟨Representation.equivOfIso ?_⟩, fun ⟨e⟩ ↦
    ⟨characterLatticeFunctor.preimageIso (ObjectProperty.isoMk _ (eS ≪≫ Rep.mkIso e ≪≫ eT.symm))⟩⟩
  exact eS.symm ≪≫ (galoisLatticeProperty k).ι.mapIso (characterLatticeFunctor.mapIso e) ≪≫ eT

end TauCeti.TorusCommHopfAlgCat
