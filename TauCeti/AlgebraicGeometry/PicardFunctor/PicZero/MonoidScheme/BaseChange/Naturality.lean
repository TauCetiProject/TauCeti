/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.BaseChange.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.Pullback

/-!
# Naturality of base change for represented rigidified Picard functors

Pulling back a class along a pointed morphism commutes with changing the base. This
identifies the base change of a dual morphism with the dual of its base change.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite


namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

attribute [local instance] baseChangeMonObj

variable {S S' : Scheme.{u}} (g : S' ⟶ S) {G H : Over S} [MonObj G] [MonObj H]

/-- On translation-invariant rigidified classes, base change commutes with pullback
along homomorphisms of monoid schemes. -/
theorem rigidifiedPicardZeroFunctorBaseChangeIso_hom_naturality (f : G ⟶ H) [IsMonHom f] :
    (Over.pullbackLeftHom g f).rigidifiedPicardZeroFunctorPullback ≫
        (rigidifiedPicardZeroFunctorBaseChangeIso G g).hom =
      (rigidifiedPicardZeroFunctorBaseChangeIso H g).hom ≫
        Functor.whiskerLeft (Over.map g).op f.rigidifiedPicardZeroFunctorPullback := by
  apply rigidifiedPicardZeroFunctor.hom_ext G (H := (Over.map g).op)
  rw [Category.assoc, rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι,
    Over.Hom.rigidifiedPicardZeroFunctorPullback_comp_ι_assoc,
    Category.assoc, ← Functor.whiskerLeft_comp,
    Over.Hom.rigidifiedPicardZeroFunctorPullback_comp_ι, Functor.whiskerLeft_comp,
    rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι_assoc]
  congr 1
  exact rigidifiedPicardFunctorBaseChangeIso_hom_naturality g
    (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
    f (Over.one_hom_left f)

variable {P Q : Over S} {P' Q' : Over S'}
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
  (hP' : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ⋙
    forget CommGrpCat).RepresentableBy P')
  (hQ' : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g H.hom)) ⋙
    forget CommGrpCat).RepresentableBy Q')

/-- The base change of a dual map agrees with the dual map of the base-changed morphism,
under the canonical comparisons of the representing schemes. -/
@[reassoc]
theorem rigidifiedPicardZeroBaseChangeIso_hom_naturality (f : G ⟶ H) [IsMonHom f] :
    hP'.rigidifiedPicardZeroPullbackMap hQ' (Over.pullbackLeftHom g f) ≫
        (rigidifiedPicardZeroBaseChangeIso G g hP hP').hom =
      (rigidifiedPicardZeroBaseChangeIso H g hQ hQ').hom ≫
        (Over.pullback g).map (hP.rigidifiedPicardZeroPullbackMap hQ f) := by
  apply ((Over.mapPullbackAdj g).homEquiv Q' P).symm.injective
  apply hP.homEquiv'.injective
  rw [homEquiv'_comp_rigidifiedPicardZeroBaseChangeIso_hom,
    Adjunction.homEquiv_naturality_right_symm,
    Functor.RepresentableBy.homEquiv'_comp_rigidifiedPicardZeroPullbackMap,
    Functor.RepresentableBy.homEquiv'_rigidifiedPicardZeroPullbackMap,
    homEquiv'_rigidifiedPicardZeroBaseChangeIso_hom]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (rigidifiedPicardZeroFunctorBaseChangeIso_hom_naturality g f) (op Q'))
      (hQ'.homEquiv' (𝟙 Q'))

end TauCeti.GroupScheme
