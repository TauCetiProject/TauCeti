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
`TauCeti.CategoryTheory.uliftCohomologyPresheaf` on `D`, the restriction maps being precomposition
with the maps of free sheaves. For the big fppf site of a scheme, its value at an object `T` is the
fppf cohomology `AlgebraicGeometry.Scheme.fppfCohomology F T n`.

For a continuous functor `u : C ⥤ D` from any site `(C, J)` on which sheafification of
`AddCommGrpCat.{max w v}`-valued presheaves exists, the higher direct image `Rⁱu_* F` is the
sheafification of the presheaf `U ↦ Hⁱ(u(U), F)` on `C`
(`CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf`). This is the
counterpart of `CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafify`, which needs the
coefficients to live in the universe of the morphisms of the target site. The proof applies that
result to `u` followed by the equivalence `ULiftHom.equiv : D ≌ ULiftHom.{w} D`, whose target has
morphisms in the coefficient universe: the higher direct images and the cohomology presheaves are
compatible with the induced equivalence of sheaf categories
(`TauCeti.CategoryTheory.ULiftHomSite.sheafEquiv`).

For a morphism of schemes `f : Y ⟶ X` and the big sites of `X` and `Y` for a topology `J`, the
functor `u` is the base change `Over.pullback f`. Then `Rⁱf_* F` is the sheafification of
`T ↦ Hⁱ(T ×_X Y, F)`. This describes the sheaf `R¹f_* F` through which the big-site Leray
sequence (`AlgebraicGeometry.Scheme.Hom.bigLerayFiveTermMap`) passes.

## Main declarations

* `TauCeti.CategoryTheory.ULiftHomSite.uliftCohomologyPresheafIso`: the presheaf
  `TauCeti.CategoryTheory.uliftCohomologyPresheaf` is the restriction to `C` of the cohomology
  presheaf of the corresponding sheaf on `ULiftHom.{w} C`.
* `CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf`: `Rⁱu_* F` is
  the sheafification of `U ↦ Hⁱ(u(U), F)`.

## References

* [Stacks Project, Lemma 21.7.4 (Tag 072W)](https://stacks.math.columbia.edu/tag/072W).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.8.1.
-/

public noncomputable section

open CategoryTheory Limits Opposite Abelian

namespace TauCeti.CategoryTheory

universe w v

namespace ULiftHomSite

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}

/-- **Cohomology presheaves with lifted coefficients.** The cohomology presheaf of an abelian sheaf
`F` on `C` with values in `AddCommGrpCat.{max w v}` is the restriction to `C` of the cohomology
presheaf of the corresponding sheaf on `ULiftHom.{w} C`, whose morphisms live in the coefficient
universe. The components are `extEquiv`. -/
def uliftCohomologyPresheafIso (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    uliftCohomologyPresheaf J F n ≅
      ULiftHom.up.op ⋙ ((sheafEquiv J).functor.obj F).cohomologyPresheaf n :=
  NatIso.ofComponents
    (fun V ↦ AddEquiv.toAddCommGrpIso ((extEquiv F V.unop n).trans
      (((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp V.unop)).symm))
    (fun {V W} f ↦ by
      ext x
      exact (cohomologyPresheaf_map_extEquiv F f.unop x).symm)

/-- The components of `uliftCohomologyPresheafIso` are `extEquiv`, read as cohomology classes on
`ULiftHom.{w} C`. -/
lemma uliftCohomologyPresheafIso_hom_app_apply (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ)
    (V : Cᵒᵖ) (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj V.unop) F n) :
    (uliftCohomologyPresheafIso F n).hom.app V x =
      (((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp V.unop)).symm
        (extEquiv F V.unop n x) :=
  (rfl)

end ULiftHomSite

end TauCeti.CategoryTheory

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory TauCeti.CategoryTheory.ULiftHomSite

universe w v u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] {D : Type w} [Category.{v} D] (u : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{max w v}]

/-- **Higher direct images are sheafified cohomology presheaves, with lifted coefficients.** Let
`u : C ⥤ D` be a continuous functor of sites, where `D` has objects in `Type w` and morphisms in
`Type v`. For an abelian sheaf `F` on `(D, K)` with values in `AddCommGrpCat.{max w v}`, the higher
direct image `Rⁱu_* F` is the sheafification of the presheaf `U ↦ Hⁱ(u(U), F)` on `C`, where
`Hⁱ(V, F) = Extⁱ(ℤ[ULift (yoneda.obj V)], F)` (`TauCeti.CategoryTheory.uliftCohomologyPresheaf`).

For the big sites of schemes and `u = Over.pullback f`, this computes `Rⁱf_* F` as the
sheafification of `T ↦ Hⁱ(T ×_X Y, F)`. -/
def sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf
    (F : Sheaf K AddCommGrpCat.{max w v}) (i : ℕ) :
    (u.sheafHigherDirectImage AddCommGrpCat.{max w v} J K i).obj F ≅
      (presheafToSheaf J AddCommGrpCat.{max w v}).obj (u.op ⋙ uliftCohomologyPresheaf K F i) :=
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
  -- Move `Rⁱu_*` to `Rⁱu'_*` of the transported sheaf and apply
  -- `sheafHigherDirectImageObjIsoSheafify` to `u'`. The result sheafifies
  -- `u'.op ⋙ P = (u ⋙ ULiftHom.up).op ⋙ P` for the cohomology presheaf `P` on `ULiftHom D`; it
  -- is reassociated by `Functor.opComp` to the restriction `u.op ⋙ ULiftHom.up.op ⋙ P` along `u`
  -- of the target of `uliftCohomologyPresheafIso`.
  ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).rightDerivedPrecompIso
      (sheafEquiv K).functor
      (u'.sheafPushforwardContinuous AddCommGrpCat.{max w v} J (topology K)) e i).app F ≪≫
    u'.sheafHigherDirectImageObjIsoSheafify J (topology K) ((sheafEquiv K).functor.obj F) i ≪≫
    (presheafToSheaf J AddCommGrpCat.{max w v}).mapIso
      (isoWhiskerRight (Functor.opComp u ULiftHom.up)
          (((sheafEquiv K).functor.obj F).cohomologyPresheaf i) ≪≫
        Functor.associator _ _ _ ≪≫
        isoWhiskerLeft u.op (uliftCohomologyPresheafIso F i).symm)

end CategoryTheory.Functor
