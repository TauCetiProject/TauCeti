/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.IsIso
public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Functoriality

/-!
# The inverse of a banded gerbe

Let `F` be a gerbe on a site `(C, J)` banded by a sheaf of abelian groups `A`. Its *inverse*
(`AbelianBanding.inverse`) is the change of band of `F` along the inversion `-𝟙 A` of `A`. It is
banded by `A` again, and it comes with a morphism `F ⟶ F⁻¹` that sends the band automorphism of a
section `a` to the band automorphism of `-a` (`bandCompatible_neg_id_iff`). Since the inversion is
an isomorphism, the inverse is always a gerbe, without any condition on the covering sieves of `J`.

The inverse is an abbreviation for a change of band, so that the results on `changeBand` apply to
it:

* `changeBandUniversal (-𝟙 A)` is its universal property: band-preserving morphisms from the inverse
  of `F` to an `A`-banded gerbe `H` are the same as morphisms `F ⟶ H` compatible with the inversion;
* `inverseMapFunctor` is its functoriality in band-preserving morphisms and their modifications,
  with the comparisons `changeBandMapIdIso (-𝟙 A)` and `changeBandMapCompIso (-𝟙 A)` for identities
  and composites.

The inverse commutes with restriction to a slice of the site (`inverseOverEquivalence`), by an
equivalence that preserves the bands in both directions.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.AbelianBanding`:

* `bandCompatible_neg_id_iff`: transformations compatible with the inversion.
* `inverse`, `inverseBanding`, `toInverse`: the inverse, its banding and the morphism to it.
* `inverseMapFunctor`: functoriality.
* `inverseOverEquivalence`, `toInverseCompInverseOverEquivalenceHomIso`: compatibility with slices.

## References

* J. Giraud, *Cohomologie non abélienne*, Chapitre IV.
* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Theorem 31.7.
-/

public noncomputable section

universe w t v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.AbelianBanding

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A transformation between `A`-banded pseudofunctors is compatible with the inversion of `A` if
and only if it sends the band automorphism of a section to the band automorphism of its inverse. -/
theorem bandCompatible_neg_id_iff {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {A : Sheaf J AddCommGrpCat.{w}} (bF : F.AbelianBanding J A) (bG : G.AbelianBanding J A)
    (η : F ⟶ G) :
    BandCompatible (-𝟙 A) bF bG η ↔
      ∀ (U : C) (x : F.obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))),
        (η.app (.mk (op U))).toFunctor.map (bF.mulEquiv U x a).asIso.hom =
          (bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) a⁻¹).asIso.hom :=
  -- The value of `-𝟙 A` at a section is by definition the negative of the section.
  bandCompatible_iff_map_mulEquiv_hom bG _ _

variable [Limits.HasPullbacks C] [∀ U : C, HasWeakSheafify (J.over U) (Type t)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type t)]
  {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{t, max (t + 1) u v}} {A : Sheaf J AddCommGrpCat.{t}}
  (b : F.AbelianBanding J A) (b' : F'.AbelianBanding J A) [F.IsGerbe J] [F'.IsGerbe J]

/-- **The inverse** of a gerbe `F` banded by `A`: its change of band along the inversion of `A`. -/
-- An abbreviation, so that the results on the change of band apply.
abbrev inverse : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{t, max (t + 1) u v} :=
  b.changeBand (-𝟙 A)

/-- The `A`-banding of the inverse. -/
abbrev inverseBanding : b.inverse.AbelianBanding J A :=
  b.changeBandBanding (-𝟙 A)

/-- The morphism from a banded gerbe to its inverse, compatible with the inversion of `A`. -/
abbrev toInverse : F ⟶ b.inverse :=
  b.toChangeBand (-𝟙 A)

/-- **The inverse as a functor** from band-preserving morphisms `F ⟶ F'` and their modifications to
band-preserving morphisms between the inverses, given by `changeBandMap (-𝟙 A)` and
`changeBandMapModification (-𝟙 A)`. -/
abbrev inverseMapFunctor :
    BandedMorphism.HomCategory b b' ⥤
      BandedMorphism.HomCategory b.inverseBanding b'.inverseBanding :=
  b.changeBandMapFunctor (-𝟙 A) b'

section Over

variable (U : C)

/-- The restriction to a slice of the morphism from a gerbe to its inverse is compatible with the
inversion of the restriction of `A`. -/
instance bandCompatible_over_toInverse :
    BandCompatible (-𝟙 ((J.overPullback AddCommGrpCat U).obj A)) (b.over U)
      (b.inverseBanding.over U) ((Over.forget U).op.toPseudofunctor.whiskerLeft b.toInverse) := by
  have h := BandCompatible.over (bF := b) (bG := b.inverseBanding) (-𝟙 A) b.toInverse U
  rwa [Functor.map_neg, Functor.map_id] at h

/-- **The inverse commutes with restriction to a slice**: the extension of the restriction of
`F ⟶ F⁻¹` to the inverse of the restriction of `F` is an equivalence with the restriction of the
inverse of `F`. -/
def inverseOverEquivalence :
    Bicategory.Equivalence (b.over U).inverse (b.inverse.over U) :=
  BandedMorphism.equivalence (b.over U).inverseBanding (b.inverseBanding.over U)
    ((b.over U).changeBandDesc (-𝟙 _) (b.inverseBanding.over U)
      ((Over.forget U).op.toPseudofunctor.whiskerLeft b.toInverse))

@[simp]
lemma inverseOverEquivalence_hom :
    (b.inverseOverEquivalence U).hom =
      (b.over U).changeBandDesc (-𝟙 _) (b.inverseBanding.over U)
        ((Over.forget U).op.toPseudofunctor.whiskerLeft b.toInverse) :=
  BandedMorphism.equivalence_hom _ _ _

/-- The equivalence from the inverse of the restriction to the restriction of the inverse preserves
the bands. -/
instance bandPreserving_inverseOverEquivalence_hom :
    BandPreserving (b.over U).inverseBanding (b.inverseBanding.over U)
      (b.inverseOverEquivalence U).hom := by
  rw [inverseOverEquivalence_hom]
  infer_instance

/-- The inverse of the equivalence from the inverse of the restriction to the restriction of the
inverse preserves the bands. -/
instance bandPreserving_inverseOverEquivalence_inv :
    BandPreserving (b.inverseBanding.over U) (b.over U).inverseBanding
      (b.inverseOverEquivalence U).inv :=
  BandedMorphism.bandPreserving_equivalence_inv (b.over U).inverseBanding _ _

/-- The equivalence from the inverse of the restriction to the restriction of the inverse restricts
along the restriction of `F` to the restriction of `F ⟶ F⁻¹`. -/
def toInverseCompInverseOverEquivalenceHomIso :
    (b.over U).toInverse ≫ (b.inverseOverEquivalence U).hom ≅
      (Over.forget U).op.toPseudofunctor.whiskerLeft b.toInverse :=
  eqToIso (by rw [inverseOverEquivalence_hom]) ≪≫
    (b.over U).toChangeBandCompChangeBandDescIso _ _ _

end Over

end CategoryTheory.Pseudofunctor.AbelianBanding
