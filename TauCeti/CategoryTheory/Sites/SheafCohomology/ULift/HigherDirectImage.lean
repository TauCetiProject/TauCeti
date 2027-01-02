/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Detection

import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Higher direct images with universe-lifted coefficients

Let `(D, K)` be a site with objects in `Type w` and morphisms in `Type v`, and let abelian sheaves
on it take values in `AddCommGrpCat.{max w v}`, where sheafification exists. This is the
situation of the big sites of schemes, whose objects live in a larger universe than their
morphisms. The cohomology of an object `V` of `D` with coefficients in such a sheaf `F` is
`Hⁿ(V, F) = Extⁿ(ℤ[ULift (yoneda.obj V)], F)`, the `Ext` group out of the free abelian sheaf
`TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor`. These groups form a presheaf
`CategoryTheory.Sheaf.uliftCohomologyPresheaf` on `D`, the restriction maps being precomposition
with the maps of free sheaves. For the big fppf site of a scheme, its value at an object `T` is the
fppf cohomology `AlgebraicGeometry.Scheme.fppfCohomology F T n`.

For a continuous functor `u : C ⥤ D` from any site `(C, J)` on which sheafification of
`AddCommGrpCat.{max w v}`-valued presheaves exists, the higher direct image `Rⁱu_* F` is the
sheafification of the presheaf `U ↦ Hⁱ(u(U), F)` on `C`
(`CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf`), naturally in
`F` (`CategoryTheory.Functor.sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf`). This is the
counterpart of `CategoryTheory.Functor.sheafHigherDirectImageIsoSheafify`, which needs the
coefficients to live in the universe of the morphisms of the target site. The proof applies that
result to `u` followed by the equivalence `ULiftHom.equiv : D ≌ ULiftHom.{w} D`, whose target has
morphisms in the coefficient universe: the higher direct images and the cohomology presheaves are
compatible with the induced equivalence of sheaf categories
(`TauCeti.CategoryTheory.ULiftHomSite.sheafEquiv`), the latter by
`TauCeti.CategoryTheory.ULiftHomSite.uliftCohomologyPresheafFunctorIso`.

For a morphism of schemes `f : Y ⟶ X` and the big sites of `X` and `Y` for a topology `J`, the
functor `u` is the base change `Over.pullback f`. Then `Rⁱf_* F` is the sheafification of
`T ↦ Hⁱ(T ×_X Y, F)`. This describes the sheaf `R¹f_* F` through which the big-site Leray
sequence (`AlgebraicGeometry.Scheme.Hom.bigLerayFiveTermMap`) passes.

## Main declarations

* `CategoryTheory.Functor.sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf`: the functor
  `Rⁱu_*` is isomorphic to `F ↦ (U ↦ Hⁱ(u(U), F))` followed by sheafification.
* `CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf`: `Rⁱu_* F` is
  the sheafification of `U ↦ Hⁱ(u(U), F)`, the component at `F` of the previous isomorphism.

## References

* [Stacks Project, Lemma 21.7.4 (Tag 072W)](https://stacks.math.columbia.edu/tag/072W).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.8.1.
-/

public noncomputable section

open CategoryTheory Limits Opposite Abelian

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory TauCeti.CategoryTheory.ULiftHomSite

universe w v u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] {D : Type w} [Category.{v} D] (u : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{max w v}]

/-- **Higher direct images are sheafified cohomology presheaves, with lifted coefficients.** Let
`u : C ⥤ D` be a continuous functor of sites, where `D` has objects in `Type w` and morphisms in
`Type v`. On abelian sheaves `F` on `(D, K)` with values in `AddCommGrpCat.{max w v}`, the higher
direct image functor `Rⁱu_*` is isomorphic to the functor sending `F` to the sheafification of the
presheaf `U ↦ Hⁱ(u(U), F)` on `C`, where `Hⁱ(V, F) = Extⁱ(ℤ[ULift (yoneda.obj V)], F)`
(`CategoryTheory.Sheaf.uliftCohomologyPresheafFunctor`). Its components are
`sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf`. -/
def sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf (i : ℕ) :
    u.sheafHigherDirectImage AddCommGrpCat.{max w v} J K i ≅
      Sheaf.uliftCohomologyPresheafFunctor K i ⋙ (whiskeringLeft _ _ _).obj u.op ⋙
        presheafToSheaf J AddCommGrpCat.{max w v} :=
  -- `u` read as a functor to the site `ULiftHom D`, whose morphisms live in the coefficient
  -- universe.
  let u' : C ⥤ ULiftHom.{w} D := u ⋙ (ULiftHom.equiv (C := D)).functor
  have : u'.IsContinuous J (topology K) := Functor.isContinuous_comp _ _ J K _
  -- Restricting along `u` is transporting to `ULiftHom D` and restricting along `u'`. The functor
  -- `(sheafEquiv K).functor` of `Equivalence.sheafCongr` restricts a sheaf along `ULiftHom.down`,
  -- and `u'.sheafPushforwardContinuous` restricts along `u ⋙ ULiftHom.up`. Both sides therefore
  -- restrict along `u ⋙ ULiftHom.up ⋙ ULiftHom.down`, which is `u` on objects and morphisms, so
  -- the two functors agree definitionally.
  let e : u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K ≅
      (sheafEquiv K).functor ⋙
        u'.sheafPushforwardContinuous AddCommGrpCat.{max w v} J (topology K) :=
    Iso.refl _
  -- Restricting presheaves along `u'.op = (u ⋙ ULiftHom.up).op` is restricting along
  -- `ULiftHom.up.op` and then along `u.op`: on a presheaf `P` this is the reassociation
  -- `(u ⋙ ULiftHom.up).op ⋙ P ≅ u.op ⋙ ULiftHom.up.op ⋙ P` along `Functor.opComp`.
  let r : (whiskeringLeft _ _ AddCommGrpCat.{max w v}).obj u'.op ≅
      (whiskeringLeft _ _ _).obj ULiftHom.up.op ⋙ (whiskeringLeft _ _ _).obj u.op :=
    (whiskeringLeft _ _ _).mapIso (Functor.opComp u ULiftHom.up)
  -- Move `Rⁱu_*` to `Rⁱu'_*` of the transported sheaf and apply
  -- `sheafHigherDirectImageIsoSheafify` to `u'`. Then reassociate by `r` and compare the
  -- cohomology presheaves by `uliftCohomologyPresheafFunctorIso`.
  (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).rightDerivedPrecompIso
      (sheafEquiv K).functor
      (u'.sheafPushforwardContinuous AddCommGrpCat.{max w v} J (topology K)) e i ≪≫
    isoWhiskerLeft (sheafEquiv K).functor
      (u'.sheafHigherDirectImageIsoSheafify J (topology K) i ≪≫
        isoWhiskerLeft (Sheaf.cohomologyPresheafFunctor (topology K) i)
          (isoWhiskerRight r (presheafToSheaf J AddCommGrpCat.{max w v}))) ≪≫
    isoWhiskerRight (uliftCohomologyPresheafFunctorIso K i).symm
      ((whiskeringLeft _ _ _).obj u.op ⋙ presheafToSheaf J AddCommGrpCat.{max w v})

/-- **Higher direct images are sheafified cohomology presheaves, with lifted coefficients**, for a
single sheaf. The higher direct image `Rⁱu_* F` is the sheafification of the presheaf
`U ↦ Hⁱ(u(U), F)` on `C` (`CategoryTheory.Sheaf.uliftCohomologyPresheaf`). This is the component
at `F` of `sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf`.

For the big sites of schemes and `u = Over.pullback f`, this computes `Rⁱf_* F` as the
sheafification of `T ↦ Hⁱ(T ×_X Y, F)`. -/
def sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf
    (F : Sheaf K AddCommGrpCat.{max w v}) (i : ℕ) :
    (u.sheafHigherDirectImage AddCommGrpCat.{max w v} J K i).obj F ≅
      (presheafToSheaf J AddCommGrpCat.{max w v}).obj (u.op ⋙ F.uliftCohomologyPresheaf i) :=
  (u.sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf J K i).app F

/-- The components of `sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf` are
`sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf`. -/
@[simp]
theorem sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf_hom_app (i : ℕ)
    (F : Sheaf K AddCommGrpCat.{max w v}) :
    (u.sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf J K i).hom.app F =
      (u.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf J K F i).hom :=
  (rfl)

/-- The components of the inverse of `sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf` are
the inverses of `sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf`. -/
@[simp]
theorem sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf_inv_app (i : ℕ)
    (F : Sheaf K AddCommGrpCat.{max w v}) :
    (u.sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf J K i).inv.app F =
      (u.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf J K F i).inv :=
  (rfl)

/-- The identification of the higher direct image with sheafified cohomology is natural in the
coefficient sheaf. -/
@[reassoc]
theorem sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf_hom_naturality
    {F G : Sheaf K AddCommGrpCat.{max w v}} (φ : F ⟶ G) (i : ℕ) :
    (u.sheafHigherDirectImage AddCommGrpCat.{max w v} J K i).map φ ≫
      (u.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf J K G i).hom =
    (u.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf J K F i).hom ≫
      (presheafToSheaf J AddCommGrpCat.{max w v}).map
        (whiskerLeft u.op ((Sheaf.uliftCohomologyPresheafFunctor K i).map φ)) :=
  (u.sheafHigherDirectImageIsoSheafifyUliftCohomologyPresheaf J K i).hom.naturality φ

end CategoryTheory.Functor
