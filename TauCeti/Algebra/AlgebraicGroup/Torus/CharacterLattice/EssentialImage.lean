/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Functoriality
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Equivalence
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization

/-!
# Every Galois lattice is the character lattice of a torus

A continuous finite free integral representation of the absolute Galois group is a finitely
generated Galois module, so it is the character module of a group of multiplicative type. Its
character group is torsion-free, so this group is a torus. Thus the character-lattice functor is
essentially surjective over every field, including imperfect fields.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Corollary 12.24.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- Every continuous integral Galois lattice occurs as the geometric character lattice
of a torus. This is the essential-surjectivity half of the classification of tori. -/
noncomputable instance TorusCommHopfAlgCat.characterLatticeFunctor_essSurj :
    (TorusCommHopfAlgCat.characterLatticeFunctor (k := k)).EssSurj where
  mem_essImage M := by
    have hM : fgGaloisModuleProperty k M.obj :=
      (fgGaloisModuleProperty_iff k _).mpr ⟨GaloisLatticeCat.instModuleFinite k M,
        (Representation.isSmooth_iff _).mpr fun x ↦ by
          simpa only [Representation.coe_stabilizer] using
            ((galoisLatticeProperty_iff k _).mp M.property).2 x⟩
    let N : FGGaloisModuleCat k := ⟨M.obj, hM⟩
    let S := (MultiplicativeTypeCommHopfAlgCat.characterFunctor (k := k)).objPreimage N
    let i : CommHopfAlgCat.geometricCharacterRepresentation S.obj.obj ≅ M.obj :=
      eqToIso (MultiplicativeTypeCommHopfAlgCat.characterFunctor_obj_obj S).symm ≪≫
        (fgGaloisModuleProperty k).ι.mapIso
          (MultiplicativeTypeCommHopfAlgCat.characterFunctor.objObjPreimageIso N)
    have hS : torusCommHopfAlgProperty k S.obj := by
      rw [S.property.torus_iff_isMulTorsionFree_geometricCharacterGroup]
      let _ : Module.Free ℤ M.obj := GaloisLatticeCat.instModuleFree k M
      have : HasUniqueDiv M.obj := .of_isTorsionFree ℤ M.obj
      let e : Additive (CommHopfAlgCat.geometricCharacterGroup S.obj.obj) ≃+ M.obj :=
        (Representation.equivOfIso i).toLinearEquiv.toAddEquiv
      let f := MulEquiv.toAdditiveLeft.symm e
      exact f.injective.isMulTorsionFree f.toMonoidHom
    refine ⟨⟨S.obj, hS⟩, ⟨ObjectProperty.isoMk _ (
      eqToIso (TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj ⟨S.obj, hS⟩) ≪≫ i)⟩⟩

end TauCeti
