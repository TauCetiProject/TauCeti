/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented
public import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Quotient sheaves as images of sheafified maps

If a map from a lifted representable presheaf has a lifted representable kernel pair,
left exact sheafification preserves the kernel pair. The image of the sheafified map
identifies with the quotient sheaf of the two projections. The comparison and its inverse
are characterized by composition with the sheafified quotient and image projections.

`quotientSheaf.isoSheafifiedImage` gives this identification.
On a subcanonical site, `quotientSheaf.toSheafifiedImage` is the epimorphism from the
representable sheaf to the image.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory.quotientSheaf

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {R U : C} {s t : R ⟶ U}
variable {F : Cᵒᵖ ⥤ Type (max v w)} (a : uliftYoneda.{w}.obj U ⟶ F)

section Image

variable [HasWeakSheafify J (Type (max v w))] [J.Subcanonical]

/-- The epimorphism from the representable sheaf to the image of a sheafified presheaf map. -/
noncomputable def toSheafifiedImage : J.uliftYoneda.{w}.obj U ⟶
    Sheaf.image ((presheafToSheaf J _).map a) :=
  (sheafificationIso _).hom ≫ Sheaf.toImage ((presheafToSheaf J _).map a)

instance : Epi (toSheafifiedImage.{w} J a) := by
  -- Name the sheafification of the underlying `J.uliftYoneda` object for instance search.
  let b : (presheafToSheaf J (Type (max v w))).obj (J.uliftYoneda.{w}.obj U).obj ⟶
      (presheafToSheaf J (Type (max v w))).obj F := (presheafToSheaf J _).map a
  change Epi ((sheafificationIso (J.uliftYoneda.{w}.obj U)).hom ≫ Sheaf.toImage b)
  infer_instance

/-- The factorization followed by the image inclusion is the sheafified map on the
representable sheaf. -/
@[reassoc (attr := simp)]
theorem toSheafifiedImage_ι : toSheafifiedImage.{w} J a ≫
    Sheaf.imageι ((presheafToSheaf J _).map a) =
      (sheafificationIso _).hom ≫ (presheafToSheaf J _).map a := by
  let b := (presheafToSheaf J _).map a
  -- The source of `b` is the sheafification of the lifted representable presheaf. It is
  -- definitionally the sheafification of `(J.uliftYoneda.obj U).obj`; the explicit composite
  -- fixes that identification before rewriting with the image factorization law.
  calc
    toSheafifiedImage.{w} J a ≫ Sheaf.imageι b =
        (sheafificationIso (J.uliftYoneda.{w}.obj U)).hom ≫ Sheaf.toImage b ≫ Sheaf.imageι b :=
      Category.assoc _ _ _
    _ = (sheafificationIso (J.uliftYoneda.{w}.obj U)).hom ≫ b :=
      congrArg _ (Sheaf.toImage_ι b)

end Image

section KernelPair

variable [HasSheafify J (Type (max v w))]

private theorem isKernelPair_sheafification_toImage
    (hk : IsKernelPair a (uliftYoneda.{w}.map t) (uliftYoneda.{w}.map s)) :
    IsKernelPair (Sheaf.toImage ((presheafToSheaf J _).map a))
      ((uliftYoneda.{w} ⋙ presheafToSheaf J _).map t)
      ((uliftYoneda.{w} ⋙ presheafToSheaf J _).map s) := by
  apply (Sheaf.isKernelPair_toImage_iff _ _ _).mpr
  exact hk.map (presheafToSheaf J (Type (max v w)))

private noncomputable def isColimit_sheafifiedImage
    (hk : IsKernelPair a (uliftYoneda.{w}.map t) (uliftYoneda.{w}.map s)) :
    IsColimit (Cofork.ofπ _ (isKernelPair_sheafification_toImage.{w} J a hk).w) := by
  let p := Sheaf.toImage ((presheafToSheaf J _).map a)
  let h := isKernelPair_sheafification_toImage.{w} J a hk
  have := IsRegularEpiCategory.regularEpiOfEpi p
  exact isColimitCoforkOfEffectiveEpi p h.cone h.isLimit

/-- The quotient sheaf of the representable kernel pair is the image of the sheafified map. -/
noncomputable def isoSheafifiedImage
    (hk : IsKernelPair a (uliftYoneda.{w}.map t) (uliftYoneda.{w}.map s)) :
    quotientSheaf.{w} J s t ≅ Sheaf.image ((presheafToSheaf J _).map a) :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitCoforkMapOfIsColimit (presheafToSheaf J (Type (max v w))) _
      (quotientPresheaf.isColimitUliftπ.{w} s t))
    (isColimit_sheafifiedImage.{w} J a hk)

/-- The sheafified quotient projection followed by the comparison is the image projection. -/
@[reassoc (attr := simp)]
theorem map_uliftπ_isoSheafifiedImage_hom
    (hk : IsKernelPair a (uliftYoneda.{w}.map t) (uliftYoneda.{w}.map s)) :
    (presheafToSheaf J _).map (quotientPresheaf.uliftπ.{w} s t) ≫
      (isoSheafifiedImage.{w} J a hk).hom = Sheaf.toImage ((presheafToSheaf J _).map a) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCoforkMapOfIsColimit (presheafToSheaf J (Type (max v w))) _
      (quotientPresheaf.isColimitUliftπ.{w} s t))
    (isColimit_sheafifiedImage.{w} J a hk) WalkingParallelPair.one

/-- The image projection followed by the inverse comparison is the sheafified quotient
projection. -/
@[reassoc (attr := simp)]
theorem toImage_isoSheafifiedImage_inv
    (hk : IsKernelPair a (uliftYoneda.{w}.map t) (uliftYoneda.{w}.map s)) :
    Sheaf.toImage ((presheafToSheaf J _).map a) ≫ (isoSheafifiedImage.{w} J a hk).inv =
      (presheafToSheaf J _).map (quotientPresheaf.uliftπ.{w} s t) :=
  (Iso.comp_inv_eq _).2 (map_uliftπ_isoSheafifiedImage_hom J a hk).symm

variable [J.Subcanonical]

/-- On a subcanonical site, the original representable projections form the kernel pair of
the map from the representable sheaf to the image. -/
theorem isKernelPair_toSheafifiedImage
    (hk : IsKernelPair a (uliftYoneda.{w}.map t) (uliftYoneda.{w}.map s)) :
    IsKernelPair (toSheafifiedImage.{w} J a)
      (J.uliftYoneda.{w}.map t) (J.uliftYoneda.{w}.map s) := by
  unfold toSheafifiedImage
  apply IsKernelPair.comp_sheafificationIso_hom
  exact isKernelPair_sheafification_toImage.{w} J a hk

/-- The quotient projection followed by the comparison is the factorization into the image. -/
@[reassoc (attr := simp)]
theorem π_isoSheafifiedImage_hom
    (hk : IsKernelPair a (uliftYoneda.{w}.map t) (uliftYoneda.{w}.map s)) :
    π J s t ≫ (isoSheafifiedImage.{w} J a hk).hom = toSheafifiedImage.{w} J a := by
  rw [π_def, Category.assoc]
  exact congrArg ((sheafificationIso (J.uliftYoneda.{w}.obj U)).hom ≫ ·)
    (map_uliftπ_isoSheafifiedImage_hom J a hk)

/-- The factorization into the image followed by the inverse comparison is the quotient
projection. -/
@[reassoc (attr := simp)]
theorem toSheafifiedImage_isoSheafifiedImage_inv
    (hk : IsKernelPair a (uliftYoneda.{w}.map t) (uliftYoneda.{w}.map s)) :
    toSheafifiedImage.{w} J a ≫ (isoSheafifiedImage.{w} J a hk).inv = π J s t :=
  (Iso.comp_inv_eq _).2 (π_isoSheafifiedImage_hom J a hk).symm

end KernelPair

end TauCeti.CategoryTheory.quotientSheaf
