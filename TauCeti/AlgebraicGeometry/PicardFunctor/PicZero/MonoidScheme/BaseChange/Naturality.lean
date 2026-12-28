/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Pullback

/-!
# Naturality of base change for represented rigidified Picard functors

Pullback of translation-invariant rigidified classes along a homomorphism of monoid schemes
commutes with changing the base. For represented functors, this identifies the base change of a
dual morphism with the dual of its base change.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite


namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

attribute [local instance] baseChangeMonObj

/-- Pulling a rigidified class on a monoid scheme back to a family commutes with base change
on the relative Picard presheaf. -/
theorem relativePicardPresheafPullback_baseChange_rigidified
    {S S' X : Scheme.{u}} {G : Over S} [MonObj G] {f : X ⟶ S}
    (g : S' ⟶ S) (v : Over.mk f ⟶ G) (T : Over S')
    (a : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))).obj (op T)) :
    let A := Over.mk (pullback.fst g G.hom)
    let U := op ((Over.map g).obj T)
    (relativePicardPresheafBaseChangeIso f g).hom.app (op T)
      ((relativePicardPresheafPullback (Over.pullbackLeftHom g v)).app (op T)
        ((rigidifiedPicardFunctorIso A.hom η[A].left (η[A].w.trans Over.tensorUnit_hom)).hom.app
          (op T) ((rigidifiedPicardZeroFunctorι A).app (op T) a))) =
    (relativePicardPresheafPullback v).app U
      ((rigidifiedPicardFunctorIso G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).hom.app U
        ((rigidifiedPicardZeroFunctorι G).app U
          ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op T) a))) := by
  let he := η[G].w.trans Over.tensorUnit_hom
  let b := baseChangeSection G.hom η[G].left he (Over.mk g)
  let hb := baseChangeSection_fst G.hom η[G].left he (Over.mk g)
  let a' : RigidifiedLineBundleClass (baseChangeSection (pullback.fst g G.hom) b hb T) :=
    (rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom))).app (op T) a
  let U := op ((Over.map g).obj T)
  have hc : (relativePicardPresheafBaseChangeIso G.hom g).hom.app (op T)
        ((rigidifiedPicardFunctorIso (pullback.fst g G.hom) b hb).hom.app (op T) a') =
      (rigidifiedPicardFunctorIso G.hom η[G].left he).hom.app U
        ((rigidifiedPicardZeroFunctorι G).app U
          ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op T) a)) := by
    have h := (rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι_assoc G g
      (Functor.whiskerLeft (Over.map g).op (rigidifiedPicardFunctorIso G.hom η[G].left he).hom))
    rw [← Functor.whiskerLeft_comp,
      rigidifiedPicardFunctorBaseChangeIso_hom_comp_whiskerLeft_iso_hom] at h
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app h (op T)) a
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, CommGrpCat.comp_apply] at hc
    exact hc.symm
  exact (relativePicardPresheafPullback_baseChange_app g v (op T)
    ((rigidifiedPicardFunctorIso (pullback.fst g G.hom) b hb).hom.app (op T) a')).trans
      (congrArg ((relativePicardPresheafPullback v).app _) hc)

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
