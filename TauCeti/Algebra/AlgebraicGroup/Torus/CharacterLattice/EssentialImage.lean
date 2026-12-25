/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Functoriality
import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Torus
import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.CharacterRepresentation
import TauCeti.RepresentationTheory.GaloisLattice.SeparableActionField

/-!
# Every Galois lattice is the character lattice of a torus

A continuous finite free integral representation of the absolute Galois group factors
through a finite Galois extension. Descending the group algebra along that extension
produces a torus. Its geometric characters recover the given representation, including
the absolute-Galois action. Thus the character-lattice functor is essentially surjective
over every field, including imperfect fields.

The finite extension is `GaloisLatticeCat.separableActionField`; the torus and its
character comparison use the invariant group-algebra constructions of `GaloisDescent`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Corollary 12.24.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- Every continuous integral Galois lattice occurs as the geometric character lattice
of a torus. This is the essential-surjectivity half of the classification of tori. -/
noncomputable instance TorusCommHopfAlgCat.characterLatticeFunctor_essSurj :
    (TorusCommHopfAlgCat.characterLatticeFunctor (k := k)).EssSurj where
  mem_essImage M := by
    -- Integral module structures are unique. Normalize the stored structure so the
    -- representation and the group-algebra construction use the same integer action.
    rcases M with ⟨@⟨V, hV1, hV2, r⟩, hM⟩
    have hmod : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
    subst hV2
    let M : GaloisLatticeCat k := ⟨Rep.of r, hM⟩
    let _ : Module.Free ℤ M.obj := GaloisLatticeCat.instModuleFree k M
    let _ : Module.Finite ℤ M.obj := GaloisLatticeCat.instModuleFinite k M
    let _ : HasUniqueDiv M.obj := .of_isTorsionFree ℤ M.obj
    let L := GaloisLatticeCat.separableActionField M
    let ρ : Representation ℤ (L ≃ₐ[k] L) M.obj :=
      GaloisLatticeCat.separableActionFieldRepresentation M
    let T : TorusCommHopfAlgCat k :=
      ⟨GaloisDescent.descendedCoordinateRing (k := k) (L := L) ρ,
        GaloisDescent.torusCommHopfAlgProperty_descendedCoordinateRing (k := k) (L := L) ρ⟩
    refine ⟨T, ⟨ObjectProperty.isoMk _ (
      eqToIso (TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj T) ≪≫
      GaloisDescent.geometricCharacterRepresentationDescendedIso ρ
        (GaloisLatticeCat.separableActionFieldRestriction M)
        (fun σ a ↦ (GaloisLatticeCat.separableActionFieldRestriction_apply M σ a).symm) ≪≫
      eqToIso (congrArg Rep.of
        (GaloisLatticeCat.separableActionFieldRepresentation_comp_restriction M)))⟩⟩

end TauCeti
