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

Let `(C, J)` and `(D, K)` be sites with objects in `Type w` and morphisms in `Type v`, and let
abelian sheaves take values in `AddCommGrpCat.{max w v}`, where sheafification exists. This is the
situation of the big sites of schemes, whose objects live in a larger universe than their
morphisms. The cohomology of an object `V` of `D` with coefficients in such a sheaf `F` is
`Hⁿ(V, F) = Extⁿ(ℤ[ULift (yoneda.obj V)], F)`, the `Ext` group out of the free abelian sheaf
`TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor`. These groups form a presheaf
`TauCeti.CategoryTheory.uliftCohomologyPresheaf` on `D`, the restriction maps being precomposition
with the maps of free sheaves. For the big fppf site of a scheme, its value at an object `T` is the
fppf cohomology `AlgebraicGeometry.Scheme.fppfCohomology F T n`.

For a continuous functor `u : C ⥤ D`, the higher direct image `Rⁱu_* F` is the sheafification of
the presheaf `U ↦ Hⁱ(u(U), F)` on `C`
(`CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf`). This is the
counterpart of `CategoryTheory.Functor.sheafHigherDirectImageObjIsoSheafify`, which needs the
coefficients to live in the universe of the morphisms. The proof transports that result along the
equivalence `ULiftHom.equiv : C ≌ ULiftHom.{w} C`, whose target has morphisms in the coefficient
universe: the higher direct images, the sheafification and the cohomology presheaves are all
compatible with the induced equivalences of sheaf categories
(`TauCeti.CategoryTheory.ULiftHomSite.sheafEquiv`).

For a morphism of schemes `f : Y ⟶ X` and the big sites of `X` and `Y` for a topology `J`, the
functor `u` is the base change `Over.pullback f`. Then `Rⁱf_* F` is the sheafification of
`T ↦ Hⁱ(T ×_X Y, F)`. This describes the sheaf `R¹f_* F` through which the big-site Leray
sequence (`AlgebraicGeometry.Scheme.Hom.bigLerayFiveTermMap`) passes.

## Main declarations

* `TauCeti.CategoryTheory.uliftCohomologyPresheaf`: the presheaf `V ↦ Hⁿ(V, F)` for coefficients in
  the universe `max w v`.
* `TauCeti.CategoryTheory.ULiftHomSite.uliftCohomologyPresheafIso`: it is the restriction to `C` of
  the cohomology presheaf of the corresponding sheaf on `ULiftHom.{w} C`.
* `TauCeti.CategoryTheory.ULiftHomSite.presheafToSheafIso`: sheafification on `C` is sheafification
  on `ULiftHom.{w} C`, transported along the equivalence.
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

section Presheaf

variable {C : Type w} [Category.{v} C] (J : GrothendieckTopology C)

/-- The cohomology presheaf `V ↦ Hⁿ(V, F) = Extⁿ(ℤ[ULift (yoneda.obj V)], F)` of an abelian sheaf
`F` with values in `AddCommGrpCat.{max w v}` on a site whose objects live in `Type w` and whose
morphisms live in `Type v`. A morphism `f : U ⟶ V` acts by precomposition with the map of free
sheaves `ℤ[ULift (yoneda.obj U)] ⟶ ℤ[ULift (yoneda.obj V)]`.

Its values are `Ext` groups by definition, as for `AlgebraicGeometry.Scheme.fppfCohomology`, so that
classes are elements of the presheaf; the body is exposed for this reason. -/
@[expose]
def uliftCohomologyPresheaf (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    Cᵒᵖ ⥤ AddCommGrpCat.{max w v} :=
  (uliftFreeYonedaSheafFunctor.{w} J).op ⋙ (extFunctor.{max w v} n).flip.obj F

variable {J}

/-- The value of `uliftCohomologyPresheaf` at `V` is `Extⁿ(ℤ[ULift (yoneda.obj V)], F)`. -/
@[simp]
lemma uliftCohomologyPresheaf_obj (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) (V : Cᵒᵖ) :
    (uliftCohomologyPresheaf J F n).obj V =
      AddCommGrpCat.of (Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj V.unop) F n) :=
  (rfl)

/-- Restriction in `uliftCohomologyPresheaf` along `f : U ⟶ V` is precomposition with the map of
free sheaves induced by `f`. -/
@[simp]
lemma uliftCohomologyPresheaf_map_apply (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) {U V : C}
    (f : U ⟶ V) (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj V) F n) :
    (uliftCohomologyPresheaf J F n).map f.op x =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map f)).comp x (zero_add n) :=
  (rfl)

end Presheaf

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

variable (J) in
/-- **Sheafification along `ULiftHom`.** Sheafifying a presheaf on `ULiftHom.{w} C` and
transporting the result to `C` is the sheafification on `C` of its restriction along
`ULiftHom.up`. Both functors are left adjoint to taking the underlying presheaf on `C`. -/
def presheafToSheafIso (P : (ULiftHom.{w} C)ᵒᵖ ⥤ AddCommGrpCat.{max w v}) :
    (sheafEquiv J).inverse.obj ((presheafToSheaf (topology J) AddCommGrpCat.{max w v}).obj P) ≅
      (presheafToSheaf J AddCommGrpCat.{max w v}).obj (ULiftHom.up.op ⋙ P) :=
  (((sheafificationAdjunction J AddCommGrpCat.{max w v}).leftAdjointUniq
    ((ULiftHom.equiv (C := C)).transportSheafificationAdjunction J (topology J)
      AddCommGrpCat.{max w v})).app (ULiftHom.up.op ⋙ P)).symm

end ULiftHomSite

end TauCeti.CategoryTheory

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory TauCeti.CategoryTheory.ULiftHomSite

universe w v

variable {C : Type w} [Category.{v} C] {D : Type w} [Category.{v} D] (u : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]

/-- **Higher direct images are sheafified cohomology presheaves, with lifted coefficients.** Let
`u : C ⥤ D` be a continuous functor between sites with objects in `Type w` and morphisms in
`Type v`. For an abelian sheaf `F` on `(D, K)` with values in `AddCommGrpCat.{max w v}`, the higher
direct image `Rⁱu_* F` is the sheafification of the presheaf `U ↦ Hⁱ(u(U), F)` on `C`, where
`Hⁱ(V, F) = Extⁱ(ℤ[ULift (yoneda.obj V)], F)` (`TauCeti.CategoryTheory.uliftCohomologyPresheaf`).

For the big sites of schemes and `u = Over.pullback f`, this computes `Rⁱf_* F` as the
sheafification of `T ↦ Hⁱ(T ×_X Y, F)`. -/
def sheafHigherDirectImageObjIsoSheafifyUliftCohomologyPresheaf
    (F : Sheaf K AddCommGrpCat.{max w v}) (i : ℕ) :
    (u.sheafHigherDirectImage AddCommGrpCat.{max w v} J K i).obj F ≅
      (presheafToSheaf J AddCommGrpCat.{max w v}).obj (u.op ⋙ uliftCohomologyPresheaf K F i) :=
  -- `u` read between the sites `ULiftHom C` and `ULiftHom D`, whose morphisms live in the
  -- coefficient universe.
  let u' : ULiftHom.{w} C ⥤ ULiftHom.{w} D :=
    (ULiftHom.equiv (C := C)).inverse ⋙ u ⋙ (ULiftHom.equiv (C := D)).functor
  have : (u ⋙ (ULiftHom.equiv (C := D)).functor).IsContinuous J (topology K) :=
    Functor.isContinuous_comp _ _ J K _
  have : u'.IsContinuous (topology J) (topology K) :=
    Functor.isContinuous_comp _ _ (topology J) J _
  -- Restricting along `u` and then transporting to `ULiftHom C` is transporting to `ULiftHom D`
  -- and restricting along `u'`: both restrict a presheaf along `ULiftHom.down ⋙ u`, since
  -- `ULiftHom.down ⋙ ULiftHom.up` is the identity functor on objects and morphisms.
  let e : u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K ⋙ (sheafEquiv J).functor ≅
      (sheafEquiv K).functor ⋙
        u'.sheafPushforwardContinuous AddCommGrpCat.{max w v} (topology J) (topology K) :=
    Iso.refl _
  -- Transport to `ULiftHom`, apply `sheafHigherDirectImageObjIsoSheafify` there, and transport
  -- the sheafification back.
  (sheafEquiv J).unitIso.app _ ≪≫
    (sheafEquiv J).inverse.mapIso
      (((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).rightDerivedCompIso
          (sheafEquiv J).functor (sheafEquiv K).functor
          (u'.sheafPushforwardContinuous AddCommGrpCat.{max w v} (topology J) (topology K))
          e i).app F ≪≫
        u'.sheafHigherDirectImageObjIsoSheafify (topology J) (topology K)
          ((sheafEquiv K).functor.obj F) i) ≪≫
    presheafToSheafIso J (u'.op ⋙ ((sheafEquiv K).functor.obj F).cohomologyPresheaf i) ≪≫
    (presheafToSheaf J AddCommGrpCat.{max w v}).mapIso
      (isoWhiskerLeft u.op (uliftCohomologyPresheafIso F i).symm)

end CategoryTheory.Functor
