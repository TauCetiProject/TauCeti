/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.RepresentationTheory.GaloisModule.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Continuous
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.CharacterRepresentation
import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.MultiplicativeType
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.SeparableDescent
import TauCeti.FieldTheory.Galois.FiniteLevel

/-!
# Groups of multiplicative type and finitely generated Galois modules

The geometric character functor is an equivalence from the coordinate Hopf algebras of groups of
multiplicative type over a field `k` to finitely generated abelian groups with a continuous action
of the absolute Galois group. On the group schemes this is the usual anti-equivalence. The field
`k` is arbitrary; in particular it may be imperfect.

Faithfulness holds because geometric characters span the coordinate algebra after extension to
the algebraic closure. Fullness is descent of equivariant character maps through the separable
closure. For essential surjectivity, the action on a finitely generated module factors through one
finite Galois extension `L/k`. The group algebra over `L` descends along this action, and its
geometric characters recover the module.

The corresponding equivalence for tori and finite free modules is the functor
`TauCeti.TorusCommHopfAlgCat.characterLatticeFunctor`.

## Main declarations

* `TauCeti.MultiplicativeTypeCommHopfAlgCat.characterFunctor`: the character functor.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.characterFunctor_essSurj`: every finitely generated
  Galois module is the character module of a group of multiplicative type.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.characterFunctor_isEquivalence`: the classification.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23.
-/

public section

open CategoryTheory

namespace TauCeti.MultiplicativeTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

private theorem characterFunctor_mem (T : MultiplicativeTypeCommHopfAlgCat k) :
    fgGaloisModuleProperty k
      (((multiplicativeTypeCommHopfAlgProperty k).ι ⋙ (finiteTypeCommHopfAlgProperty k).ι ⋙
        CommHopfAlgCat.geometricCharacterFunctor).obj T) := by
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, CommHopfAlgCat.geometricCharacterFunctor_obj]
  exact (fgGaloisModuleProperty_ofMulDistribMulAction_iff k _).mpr
    ⟨inferInstance, CommHopfAlgCat.stabilizer_groupLike_isOpen⟩

/-- The character functor from coordinate Hopf algebras of groups of multiplicative type to
finitely generated Galois modules. On the group schemes this functor is contravariant. -/
noncomputable def characterFunctor : MultiplicativeTypeCommHopfAlgCat k ⥤ FGGaloisModuleCat k :=
  (fgGaloisModuleProperty k).lift
    ((multiplicativeTypeCommHopfAlgProperty k).ι ⋙ (finiteTypeCommHopfAlgProperty k).ι ⋙
      CommHopfAlgCat.geometricCharacterFunctor) characterFunctor_mem

/-- The integral representation underlying the character module is the geometric character group
with its absolute-Galois action. -/
@[simp]
theorem characterFunctor_obj_obj (T : MultiplicativeTypeCommHopfAlgCat k) :
    ((characterFunctor (k := k)).obj T).obj =
      CommHopfAlgCat.geometricCharacterRepresentation T.obj.obj :=
  -- Unfolding `characterFunctor`, `ObjectProperty.lift` and the inclusions `ι` leaves the object
  -- map of `geometricCharacterFunctor` at the underlying Hopf algebra `T.obj.obj`.
  CommHopfAlgCat.geometricCharacterFunctor_obj T.obj.obj

/-- The morphism part of `characterFunctor` is the induced equivariant character map. -/
@[simp]
theorem characterFunctor_map_hom {S T : MultiplicativeTypeCommHopfAlgCat k} (f : S ⟶ T) :
    ((characterFunctor (k := k)).map f).hom =
      eqToHom (characterFunctor_obj_obj S) ≫
        CommHopfAlgCat.geometricCharacterRepresentationMap f.hom.hom ≫
          eqToHom (characterFunctor_obj_obj T).symm :=
  -- The same unfolding as for objects leaves the morphism map of `geometricCharacterFunctor` at
  -- `f.hom.hom`. The `eqToHom` terms agree with those there by proof irrelevance.
  CommHopfAlgCat.geometricCharacterFunctor_map f.hom.hom

/-- A morphism of coordinate Hopf algebras of groups of multiplicative type is determined by its
map on character modules. -/
instance characterFunctor_faithful : (characterFunctor (k := k)).Faithful where
  map_injective {S T} f g hfg := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply S.property.geometricCharacterRepresentationMap_injective
    have h := congrArg (·.hom) hfg
    simpa only [characterFunctor_map_hom, cancel_epi, cancel_mono] using h

/-- Every equivariant map of character modules is induced by a morphism of coordinate Hopf
algebras, over any field. -/
instance characterFunctor_full : (characterFunctor (k := k)).Full where
  map_surjective {S T} f := by
    obtain ⟨g, hg⟩ :=
      S.property.geometricCharacterRepresentationMap_surjective_of_multiplicativeType T.property
        (eqToHom (characterFunctor_obj_obj S).symm ≫ f.hom ≫
          eqToHom (characterFunctor_obj_obj T))
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk g), ObjectProperty.hom_ext _ ?_⟩
    simp [hg]

/-- Every finitely generated abelian group with a continuous action of the absolute Galois group
is the character module of a group of multiplicative type. -/
instance characterFunctor_essSurj : (characterFunctor (k := k)).EssSurj where
  mem_essImage M := by
    -- Integral module structures are unique, so the stored one may be taken to be canonical.
    rcases M with ⟨@⟨V, hV1, hV2, ρ⟩, hM⟩
    obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
    obtain ⟨hfin, hsmooth⟩ := (fgGaloisModuleProperty_iff k _).mp hM
    have : Module.Finite ℤ V := hfin
    obtain ⟨⟨L⟩, ρL, hρL, _⟩ :=
      (MonoidHom.isOpen_ker_iff_exists_existsUnique_comp_restrictNormalHom_eq ρ).mp
        (Representation.IsSmooth.isOpen_ker (ρ := ρ))
    refine ⟨⟨GaloisDescent.descendedCoordinateRing ρL,
      GaloisDescent.multiplicativeTypeCommHopfAlgProperty_descendedCoordinateRing ρL⟩,
      ⟨ObjectProperty.isoMk _ (eqToIso (characterFunctor_obj_obj _) ≪≫
        eqToIso (congrArg CommHopfAlgCat.geometricCharacterRepresentation
          (GaloisDescent.descendedCoordinateRing_obj ρL)) ≪≫
        GaloisDescent.geometricCharacterRepresentationDescendedIso ρL ≪≫
        eqToIso (congrArg Rep.of hρL))⟩⟩

/-- **Classification of groups of multiplicative type.** Over any field, the character functor is
an equivalence from coordinate Hopf algebras of groups of multiplicative type to finitely generated
abelian groups with a continuous action of the absolute Galois group. -/
instance characterFunctor_isEquivalence : (characterFunctor (k := k)).IsEquivalence where

end TauCeti.MultiplicativeTypeCommHopfAlgCat
