/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.RelationFamily.Basic
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.SheafifiedImage

/-!
# The quotient as the sheaf image of the relation family

On a subcanonical site, a closed equivalence relation on `Z` is the kernel pair of the map
from the representable sheaf of `Z` to the image of the sheafified family classifier.
This description uses no representability hypothesis on the functor of closed subschemes.

On any site with left exact sheafification, `quotientSheafIsoImage` identifies the quotient
sheaf with the image and matches the sheafified quotient projection with the image projection.
On a subcanonical site these also give the corresponding maps from the representable sheaf.

This sheaf quotient uses the image of the family of equivalence classes in Kleiman's
construction without assuming the family functor is representable by a scheme.

## References

* S. L. Kleiman, [The Picard scheme](https://arxiv.org/abs/math/0504020),
  Lemma 4.9 and its proof, pp. 30–31 of the preprint.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.CategoryTheory

namespace TauCeti.AlgebraicGeometry.RelationFamily

universe w u

noncomputable section

variable {S Z R : Scheme.{u}} {f : Z ⟶ S} {i : R ⟶ pullback f f}
variable (J : GrothendieckTopology (Over S))

section Classifier

variable [HasWeakSheafify J (Type (max u w))]

/-- The sheafification of the relation family classifier, with values lifted to the universe
in which the site admits sheafification. -/
def sheafifiedClassifier (I : (pullback f f).IdealSheafData) :
    (uliftYoneda.{w} ⋙ presheafToSheaf J (Type (max u w))).obj (Over.mk f) ⟶
      (presheafToSheaf J (Type (max u w))).obj (baseChangeIdealSheafFunctor f ⋙
        uliftFunctor.{w, u}) :=
  (presheafToSheaf J (Type (max u w))).map
    (Functor.whiskerRight (relationFamily I) uliftFunctor.{w, u})

/-- On sections from the lifted representable presheaf, the sheafified classifier sends a
section to its family of classes followed by the unit of sheafification. -/
theorem toSheafify_sheafifiedClassifier_hom (I : (pullback f f).IdealSheafData) :
    toSheafify J (uliftYoneda.{w}.obj (Over.mk f)) ≫ (sheafifiedClassifier.{w} J I).hom =
      Functor.whiskerRight (relationFamily I) uliftFunctor.{w, u} ≫ toSheafify J _ :=
  (toSheafify_naturality J (Functor.whiskerRight (relationFamily I) uliftFunctor.{w, u})).symm

end Classifier

section Image

variable [HasWeakSheafify J (Type (max u w))] [J.Subcanonical]

/-- The classifier on the representable sheaf, with codomain restricted to its image. -/
def toClassifierImage (I : (pullback f f).IdealSheafData) :
    J.uliftYoneda.{w}.obj (Over.mk f) ⟶ Sheaf.image (sheafifiedClassifier.{w} J I) :=
  quotientSheaf.toSheafifiedImage.{w} J (Functor.whiskerRight (relationFamily I) uliftFunctor.{w})

/-- Composing the classifier into its image with the image inclusion recovers the classifier
on the representable sheaf. -/
@[reassoc (attr := simp)]
theorem toClassifierImage_ι (I : (pullback f f).IdealSheafData) :
    toClassifierImage.{w} J I ≫ Sheaf.imageι (sheafifiedClassifier.{w} J I) =
      (sheafificationIso _).hom ≫ sheafifiedClassifier.{w} J I := by
  unfold toClassifierImage sheafifiedClassifier
  exact quotientSheaf.toSheafifiedImage_ι.{w} J
    (Functor.whiskerRight (relationFamily I) uliftFunctor.{w})

instance (I : (pullback f f).IdealSheafData) : Epi (toClassifierImage.{w} J I) := by
  unfold toClassifierImage sheafifiedClassifier
  exact (inferInstance : Epi (quotientSheaf.toSheafifiedImage.{w} J
    (Functor.whiskerRight (relationFamily I) uliftFunctor.{w})))

end Image

section KernelPair

variable [HasSheafify J (Type (max u w))]

private theorem isKernelPair_uliftRelationFamily
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] :
    IsKernelPair (Functor.whiskerRight (relationFamily i.ker) uliftFunctor.{w})
      (uliftYoneda.{w}.map (fst i)) (uliftYoneda.{w}.map (snd i)) :=
  (isKernelPair_relationFamily hrel).map ((Functor.whiskeringRight (Over S)ᵒᵖ _ _).obj
    uliftFunctor.{w})

/-- The quotient sheaf of the relation is the image of its family classifier.
Taking `J` to be the fppf topology gives the fppf quotient on schemes over `S` in any
universe with sheafification. -/
def quotientSheafIsoImage
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] :
    quotientSheaf.{w} J (snd i) (fst i) ≅ Sheaf.image (sheafifiedClassifier.{w} J i.ker) :=
  quotientSheaf.isoSheafifiedImage.{w} J
    (Functor.whiskerRight (relationFamily i.ker) uliftFunctor.{w})
    (isKernelPair_uliftRelationFamily.{w} hrel)

/-- Composing the sheafified quotient projection with the comparison gives the classifier
projection onto its image. -/
@[reassoc (attr := simp)]
theorem map_uliftπ_quotientSheafIsoImage_hom
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] :
    (presheafToSheaf J _).map (quotientPresheaf.uliftπ.{w} (snd i) (fst i)) ≫
      (quotientSheafIsoImage.{w} J hrel).hom = Sheaf.toImage (sheafifiedClassifier.{w} J i.ker) :=
  quotientSheaf.map_uliftπ_isoSheafifiedImage_hom.{w} J
    (Functor.whiskerRight (relationFamily i.ker) uliftFunctor.{w})
    (isKernelPair_uliftRelationFamily.{w} hrel)

/-- Composing the classifier projection with the inverse comparison gives the sheafified
quotient projection. -/
@[reassoc (attr := simp)]
theorem toImage_quotientSheafIsoImage_inv
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] :
    Sheaf.toImage (sheafifiedClassifier.{w} J i.ker) ≫ (quotientSheafIsoImage.{w} J hrel).inv =
      (presheafToSheaf J _).map (quotientPresheaf.uliftπ.{w} (snd i) (fst i)) :=
  quotientSheaf.toImage_isoSheafifiedImage_inv.{w} J
    (Functor.whiskerRight (relationFamily i.ker) uliftFunctor.{w})
    (isKernelPair_uliftRelationFamily.{w} hrel)

variable [J.Subcanonical]

/-- On a subcanonical site the two representable projections form the kernel pair of
the classifier onto its image. -/
theorem isKernelPair_toClassifierImage
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] :
    IsKernelPair (toClassifierImage.{w} J i.ker) (J.uliftYoneda.{w}.map (fst i))
      (J.uliftYoneda.{w}.map (snd i)) := by
  simpa only [toClassifierImage, sheafifiedClassifier] using
    quotientSheaf.isKernelPair_toSheafifiedImage.{w} J
      (Functor.whiskerRight (relationFamily i.ker) uliftFunctor.{w})
      (isKernelPair_uliftRelationFamily.{w} hrel)

/-- Under the comparison, the quotient projection sends a point to its family of classes. -/
@[reassoc (attr := simp)]
theorem π_quotientSheafIsoImage_hom
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] :
    quotientSheaf.π.{w} J (snd i) (fst i) ≫ (quotientSheafIsoImage.{w} J hrel).hom =
      toClassifierImage.{w} J i.ker := by
  simpa only [quotientSheafIsoImage, toClassifierImage, sheafifiedClassifier] using
    quotientSheaf.π_isoSheafifiedImage_hom.{w} J
      (Functor.whiskerRight (relationFamily i.ker) uliftFunctor.{w})
      (isKernelPair_uliftRelationFamily.{w} hrel)

/-- The inverse comparison sends the family of a point to its quotient class. -/
@[reassoc (attr := simp)]
theorem toClassifierImage_quotientSheafIsoImage_inv
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] :
    toClassifierImage.{w} J i.ker ≫ (quotientSheafIsoImage.{w} J hrel).inv =
      quotientSheaf.π.{w} J (snd i) (fst i) := by
  simpa only [quotientSheafIsoImage, toClassifierImage, sheafifiedClassifier] using
    quotientSheaf.toSheafifiedImage_isoSheafifiedImage_inv.{w} J
      (Functor.whiskerRight (relationFamily i.ker) uliftFunctor.{w})
      (isKernelPair_uliftRelationFamily.{w} hrel)

end KernelPair

end

end TauCeti.AlgebraicGeometry.RelationFamily
