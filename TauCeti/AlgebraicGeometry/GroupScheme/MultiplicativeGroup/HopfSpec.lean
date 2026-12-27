/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Characters of affine group schemes

The multiplicative group over `Spec R` is the Hopf spectrum of the Laurent group algebra.
Thus a group-like element of a coordinate Hopf algebra gives a character, which is trivial
exactly when the element is one. These results apply over any commutative ring.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.GroupScheme

universe u

noncomputable section

/-- The coordinate Hopf algebra of `Gm` over `Spec R`. -/
abbrev gmCoordinates (R : Type u) [CommRing R] : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R (MonoidAlgebra R (ULift.{u} (Multiplicative ℤ)))

/-- The multiplicative group over `Spec R` is the Hopf spectrum of the Laurent group algebra. -/
def gmHopfSpecIso (R : Type u) [CommRing R] :
    Gm (Spec (.of R)) ≅ (hopfSpec (.of R)).obj (op (gmCoordinates R)) :=
  diagonalizableGroupSpecIso R DiagonalizableGroup.multiplicativeCharacterGroup ≪≫
    eqToIso (DiagonalizableGroup.groupScheme_def R DiagonalizableGroup.multiplicativeCharacterGroup)

private def characterCoordinates {R : Type u} [CommRing R] {A : _root_.CommHopfAlgCat.{u} R}
    (x : GroupLike R A) : gmCoordinates R ⟶ A :=
  _root_.CommHopfAlgCat.ofHom (GroupLike.characterCoordinateMap x)

private theorem characterCoordinates_one {R : Type u} [CommRing R]
    (A : _root_.CommHopfAlgCat.{u} R) :
    characterCoordinates (1 : GroupLike R A) =
      _root_.CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R (gmCoordinates R)) ≫
        _root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R A) := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply MonoidAlgebra.bialgHom_ext
  · intro m
    simp [characterCoordinates, GroupLike.characterCoordinateMap_single,
      Bialgebra.unitBialgHom]
  · exact Subsingleton.elim _ _

/-- The character of an affine group scheme associated with a group-like element. -/
def _root_.GroupLike.hopfSpecCharacter {R : Type u} [CommRing R] {A : _root_.CommHopfAlgCat.{u} R}
    (x : GroupLike R A) : (hopfSpec (.of R)).obj (op A) ⟶ Gm (Spec (.of R)) :=
  (hopfSpec (.of R)).map (characterCoordinates x).op ≫ (gmHopfSpecIso R).inv

/-- In Laurent coordinates, a character is the Hopf spectrum map of its coordinate map. -/
@[reassoc (attr := simp)]
theorem _root_.GroupLike.hopfSpecCharacter_comp_gmHopfSpecIso_hom {R : Type u} [CommRing R]
    {A : _root_.CommHopfAlgCat.{u} R} (x : GroupLike R A) :
    x.hopfSpecCharacter ≫ (gmHopfSpecIso R).hom =
      (hopfSpec (.of R)).map (_root_.CommHopfAlgCat.ofHom x.characterCoordinateMap).op := by
  simp [GroupLike.hopfSpecCharacter, characterCoordinates]

/-- The group-like identity defines the trivial character. -/
@[simp]
theorem _root_.GroupLike.hopfSpecCharacter_one {R : Type u} [CommRing R]
    (A : _root_.CommHopfAlgCat.{u} R) : (1 : GroupLike R A).hopfSpecCharacter = 0 := by
  rw [GroupLike.hopfSpecCharacter, characterCoordinates_one, op_comp, Functor.map_comp,
    Category.assoc]
  have h := hopfSpec_base_isZero (k := R)
  have hz : (hopfSpec (.of R)).map
      (_root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R A)).op = 0 := h.eq_of_tgt _ _
  rw [hz, zero_comp]

/-- A character determines the group-like element defining it. -/
theorem _root_.GroupLike.hopfSpecCharacter_injective {R : Type u} [CommRing R]
    (A : _root_.CommHopfAlgCat.{u} R) :
    Function.Injective (GroupLike.hopfSpecCharacter : GroupLike R A → _) := by
  intro x y h
  have hp : (characterCoordinates x).op = (characterCoordinates y).op :=
    (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_injective
      ((cancel_mono (gmHopfSpecIso R).inv).mp h)
  exact GroupLike.characterCoordinateMap_injective
    (congrArg _root_.CommHopfAlgCat.Hom.hom (Quiver.Hom.op_inj hp))

end

end TauCeti.GroupScheme
