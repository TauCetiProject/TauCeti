/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Equivalence

/-!
# Faithfulness of the torus character-lattice functor

Morphisms of tori over any field are determined by their pullbacks on geometric character
lattices. This is the uniqueness part of the classification of tori by Galois lattices.
The character-lattice functor is the restriction to tori of the character functor of groups of
multiplicative type, so faithfulness is inherited from there.
-/

public section

open CategoryTheory

namespace TauCeti.TorusCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- The character-lattice functor of tori is the restriction to tori of the character functor of
groups of multiplicative type, after forgetting that the modules are free or finitely generated. -/
noncomputable def characterLatticeFunctorCompιIso :
    characterLatticeFunctor (k := k) ⋙ (galoisLatticeProperty k).ι ≅
      ObjectProperty.ιOfLE (torusCommHopfAlgProperty.multiplicativeType k) ⋙
        MultiplicativeTypeCommHopfAlgCat.characterFunctor ⋙ (fgGaloisModuleProperty k).ι :=
  NatIso.ofComponents
    (fun T ↦ eqToIso ((characterLatticeFunctor_obj_obj T).trans
      (MultiplicativeTypeCommHopfAlgCat.characterFunctor_obj_obj
        ((ObjectProperty.ιOfLE (torusCommHopfAlgProperty.multiplicativeType k)).obj T)).symm))
    fun f ↦ by
      simp [characterLatticeFunctor_map_hom,
        MultiplicativeTypeCommHopfAlgCat.characterFunctor_map_hom]

/-- The components of `characterLatticeFunctorCompιIso` identify the two descriptions of the
geometric character representation of a torus: they are `eqToHom` of the equality of objects. -/
@[simp]
theorem characterLatticeFunctorCompιIso_hom_app (T : TorusCommHopfAlgCat k) :
    characterLatticeFunctorCompιIso.hom.app T =
      eqToHom ((characterLatticeFunctor_obj_obj T).trans
        (MultiplicativeTypeCommHopfAlgCat.characterFunctor_obj_obj
          ((ObjectProperty.ιOfLE (torusCommHopfAlgProperty.multiplicativeType k)).obj T)).symm) :=
  (rfl)

/-- The inverse components of `characterLatticeFunctorCompιIso` are `eqToHom` of the reverse
equality of objects. -/
@[simp]
theorem characterLatticeFunctorCompιIso_inv_app (T : TorusCommHopfAlgCat k) :
    characterLatticeFunctorCompιIso.inv.app T =
      eqToHom ((characterLatticeFunctor_obj_obj T).trans
        (MultiplicativeTypeCommHopfAlgCat.characterFunctor_obj_obj
          ((ObjectProperty.ιOfLE
            (torusCommHopfAlgProperty.multiplicativeType k)).obj T)).symm).symm :=
  (rfl)

/-- The geometric character-lattice functor is faithful over every field. -/
instance characterLatticeFunctor_faithful :
    (characterLatticeFunctor (k := k)).Faithful :=
  Functor.Faithful.of_comp_iso characterLatticeFunctorCompιIso

end TauCeti.TorusCommHopfAlgCat
