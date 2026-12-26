/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
public import TauCeti.RepresentationTheory.GaloisLattice.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Intertwining

/-!
# The character-lattice functor of tori

The character group of a torus is a finite free `ℤ`-module with a continuous action of the
absolute Galois group. Here continuity is expressed without choosing topology data on the
underlying module: every vector has an open stabilizer, which is the standard criterion for an
action on a discrete space.

These objects form the category `GaloisLatticeCat k`, defined in the generic representation-theory
module `TauCeti.RepresentationTheory.GaloisLattice.Basic`. The functorial geometric-character
construction restricts to a functor from coordinate Hopf algebras of tori to that category.
Because coordinate rings are contravariant in affine group schemes, this is the contravariant
character-lattice functor from tori themselves.

## Main declarations

* `TauCeti.TorusCommHopfAlgCat.characterLatticeFunctor`: the character-lattice functor on
  coordinate Hopf algebras of tori.
* `TauCeti.TorusCommHopfAlgCat.characterLatticeDualEquiv`: functionals on the character lattice of a
  torus are functionals on its group of geometric characters, Galois equivariantly.

## References

See J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Corollary 12.24.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace TorusCommHopfAlgCat

variable {k : Type u} [Field k]

private theorem characterLatticeFunctor_mem (T : TorusCommHopfAlgCat k) :
    galoisLatticeProperty k
      (((torusCommHopfAlgProperty k).ι ⋙
        (finiteTypeCommHopfAlgProperty k).ι ⋙
          CommHopfAlgCat.geometricCharacterFunctor).obj T) := by
  simp only [Functor.comp_obj, ObjectProperty.ι_obj,
    CommHopfAlgCat.geometricCharacterFunctor_obj]
  exact (galoisLatticeProperty_ofMulDistribMulAction_iff k _).mpr
    ⟨⟨inferInstance, inferInstance⟩,
      CommHopfAlgCat.stabilizer_groupLike_isOpen⟩

/-- The character-lattice functor from coordinate Hopf algebras of tori to continuous integral
Galois lattices. On the corresponding affine group schemes this functor is contravariant. -/
noncomputable def characterLatticeFunctor :
    TorusCommHopfAlgCat k ⥤ GaloisLatticeCat k :=
  (galoisLatticeProperty k).lift
    ((torusCommHopfAlgProperty k).ι ⋙
      (finiteTypeCommHopfAlgProperty k).ι ⋙ CommHopfAlgCat.geometricCharacterFunctor)
    characterLatticeFunctor_mem

/-- The underlying integral representation of a torus's character lattice is its geometric
character group with the absolute-Galois action. -/
@[simp]
theorem characterLatticeFunctor_obj_obj
    (T : TorusCommHopfAlgCat k) :
    ((characterLatticeFunctor (k := k)).obj T).obj =
      CommHopfAlgCat.geometricCharacterRepresentation T.obj.obj :=
  by
    simpa only [characterLatticeFunctor, ObjectProperty.ι_obj, Functor.comp_obj,
      CommHopfAlgCat.geometricCharacterFunctor_obj] using
        ObjectProperty.ι_obj_lift_obj
          (galoisLatticeProperty k)
          ((torusCommHopfAlgProperty k).ι ⋙
            (finiteTypeCommHopfAlgProperty k).ι ⋙ CommHopfAlgCat.geometricCharacterFunctor)
          characterLatticeFunctor_mem T

/-- The morphism part of `characterLatticeFunctor` is the induced equivariant character map. -/
@[simp]
theorem characterLatticeFunctor_map_hom {S T : TorusCommHopfAlgCat k} (f : S ⟶ T) :
    ((characterLatticeFunctor (k := k)).map f).hom =
      eqToHom (characterLatticeFunctor_obj_obj S) ≫
        CommHopfAlgCat.geometricCharacterRepresentationMap f.hom.hom ≫
          eqToHom (characterLatticeFunctor_obj_obj T).symm := by
  have hlift : ((characterLatticeFunctor (k := k)).map f).hom =
      (((torusCommHopfAlgProperty k).ι ⋙
        (finiteTypeCommHopfAlgProperty k).ι ⋙
          CommHopfAlgCat.geometricCharacterFunctor).map f) := by
    simpa only [characterLatticeFunctor, ObjectProperty.ι_map] using
      ObjectProperty.ι_obj_lift_map
        (galoisLatticeProperty k)
        ((torusCommHopfAlgProperty k).ι ⋙
          (finiteTypeCommHopfAlgProperty k).ι ⋙
            CommHopfAlgCat.geometricCharacterFunctor)
        characterLatticeFunctor_mem f
  rw [hlift]
  simp only [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.ι_obj,
    CommHopfAlgCat.geometricCharacterFunctor_map]
  rw [show CommHopfAlgCat.geometricCharacterFunctor_obj S.obj.obj =
      characterLatticeFunctor_obj_obj S from Subsingleton.elim _ _,
    show CommHopfAlgCat.geometricCharacterFunctor_obj T.obj.obj =
      characterLatticeFunctor_obj_obj T from Subsingleton.elim _ _]
  -- After explicitly identifying the two object-equality proofs, both composites are the same
  -- morphism definitionally.
  rfl

/-- Integral functionals on the character lattice of a torus, as an object of `GaloisLatticeCat k`,
are integral functionals on its group of geometric characters. The identification is Galois
equivariant (`characterDualRepresentation_characterLatticeDualEquiv`). -/
noncomputable def characterLatticeDualEquiv (T : TorusCommHopfAlgCat k) :
    Module.Dual ℤ (characterLatticeFunctor.obj T).obj ≃ₗ[ℤ]
      Module.Dual ℤ (CommHopfAlgCat.additiveCharacterGroup T.obj.obj) :=
  (Representation.equivOfIso (eqToIso (characterLatticeFunctor_obj_obj T))).dual.toLinearEquiv

/-- `characterLatticeDualEquiv` is precomposition with the identification of
`characterLatticeFunctor_obj_obj`. -/
@[simp]
theorem characterLatticeDualEquiv_apply_apply (T : TorusCommHopfAlgCat k)
    (μ : Module.Dual ℤ (characterLatticeFunctor.obj T).obj)
    (x : CommHopfAlgCat.additiveCharacterGroup T.obj.obj) :
    characterLatticeDualEquiv T μ x =
      μ ((eqToHom (characterLatticeFunctor_obj_obj T).symm).hom x) :=
  -- By definition, the carrier of `geometricCharacterRepresentation H` is
  -- `additiveCharacterGroup H`, and the inverse of `equivOfIso (eqToIso h)` is the map underlying
  -- `eqToHom h.symm`.
  (Representation.equivOfIso (eqToIso (characterLatticeFunctor_obj_obj T))).dual_apply_apply μ x

/-- The inverse of `characterLatticeDualEquiv` is precomposition with the identification of
`characterLatticeFunctor_obj_obj`. -/
@[simp]
theorem characterLatticeDualEquiv_symm_apply_apply (T : TorusCommHopfAlgCat k)
    (μ : Module.Dual ℤ (CommHopfAlgCat.additiveCharacterGroup T.obj.obj))
    (x : (characterLatticeFunctor.obj T).obj) :
    (characterLatticeDualEquiv T).symm μ x =
      μ ((eqToHom (characterLatticeFunctor_obj_obj T)).hom x) := by
  obtain ⟨μ, rfl⟩ := (characterLatticeDualEquiv T).surjective μ
  rw [LinearEquiv.symm_apply_apply]
  -- By definition, but not for `rw`, `geometricCharacterRepresentation H` has the carrier
  -- `additiveCharacterGroup H`.
  refine Eq.trans ?_ (characterLatticeDualEquiv_apply_apply T μ _).symm
  rw [← Rep.comp_apply, eqToHom_trans, eqToHom_refl, Rep.id_apply]

/-- `characterLatticeDualEquiv` is equivariant for the contragredient Galois actions. -/
@[simp]
theorem characterDualRepresentation_characterLatticeDualEquiv (T : TorusCommHopfAlgCat k)
    (σ : Field.absoluteGaloisGroup k) (μ : Module.Dual ℤ (characterLatticeFunctor.obj T).obj) :
    CommHopfAlgCat.characterDualRepresentation T.obj.obj σ (characterLatticeDualEquiv T μ) =
      characterLatticeDualEquiv T ((characterLatticeFunctor.obj T).obj.ρ.dual σ μ) := by
  ext x
  rw [CommHopfAlgCat.characterDualRepresentation_apply_apply, characterLatticeDualEquiv_apply_apply,
    characterLatticeDualEquiv_apply_apply, Representation.dual_apply_apply,
    ← CommHopfAlgCat.geometricCharacterRepresentation_ρ_apply_apply]
  -- By definition, but not for `rw`, `geometricCharacterRepresentation H` has the carrier
  -- `additiveCharacterGroup H`.
  exact congr(μ $(Rep.hom_comm_apply (eqToHom (characterLatticeFunctor_obj_obj T).symm) σ⁻¹ x))

end TorusCommHopfAlgCat

end TauCeti
