/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.BaseChange.Coherence
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Curve.Poincare
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Curve.Jacobian
import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange.Composition

/-!
# Base change of curve pullback to degree-zero Picard components

The map from a represented translation-invariant rigidified Picard functor to the
degree-zero Picard component of a curve commutes with base change when the chosen
representatives over both bases are locally Noetherian and preconnected.
The identity comparison recovers the original pullback; the tower comparison relates
successive base changes to the direct base change.
Over fields this identifies pullback to the Jacobian after extension of scalars.
For a pointed morphism the transported pullback respects the Poincaré rigidification when
the degree-zero presheaf over the new base maps isomorphically to its fppf sheafification.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

attribute [local instance] baseChangeMonObj

private theorem pullbackLeftHom_comp_baseChangeMonoidCompIso_inv
    {S S' S'' X : Scheme.{u}} {G : Over S} {f : X ⟶ S}
    (g : S' ⟶ S) (v : Over.mk f ⟶ G) (h : S'' ⟶ S') :
    Over.pullbackLeftHom (h ≫ g) v ≫ (baseChangeMonoidCompIso (G := G) g h).inv =
      (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
        Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f))) ≫
        Over.pullbackLeftHom h (Over.pullbackLeftHom g v) := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.homMk_left, Over.pullbackLeftHom_left,
    baseChangeMonoidCompIso_inv_left]
  exact (Over.pullbackRightPullbackFstIso_inv_naturality g h v).symm

private theorem relativePicardPresheafPullback_tower_app
    {S S' S'' X : Scheme.{u}} {G : Over S} [MonObj G] {f : X ⟶ S}
    (g : S' ⟶ S) (v : Over.mk f ⟶ G) (h : S'' ⟶ S') (R : Over S'')
    (a : (rigidifiedPicardZeroFunctor
      (Over.mk (pullback.fst h (Over.mk (pullback.fst g G.hom)).hom))).obj (op R)) :
    let A := Over.mk (pullback.fst (h ≫ g) G.hom)
    let B := Over.mk (pullback.fst h (Over.mk (pullback.fst g G.hom)).hom)
    let x := (rigidifiedPicardFunctorIso B.hom η[B].left (η[B].w.trans Over.tensorUnit_hom)).hom.app
      (op R) ((rigidifiedPicardZeroFunctorι B).app (op R) a)
    (relativePicardPresheaf f).map ((Over.mapComp h g).inv.app R).op
      ((relativePicardPresheafBaseChangeIso f (h ≫ g)).hom.app (op R)
        ((relativePicardPresheafPullback (Over.pullbackLeftHom (h ≫ g) v)).app (op R)
          ((rigidifiedPicardFunctorIso A.hom η[A].left (η[A].w.trans Over.tensorUnit_hom)).hom.app
            (op R) ((rigidifiedPicardZeroFunctorι A).app (op R)
              (((baseChangeMonoidCompIso (G := G) g h).inv.rigidifiedPicardZeroFunctorPullback).app
                (op R) a))))) =
      (relativePicardPresheafBaseChangeIso f g).hom.app (op ((Over.map h).obj R))
        ((relativePicardPresheafBaseChangeIso (pullback.fst g f) h).hom.app (op R)
          ((relativePicardPresheafPullback (Over.pullbackLeftHom h (Over.pullbackLeftHom g v))).app
            (op R) x)) := by
  dsimp only
  let A := Over.mk (pullback.fst (h ≫ g) G.hom)
  let B := Over.mk (pullback.fst h (Over.mk (pullback.fst g G.hom)).hom)
  let k := (baseChangeMonoidCompIso (G := G) g h).inv
  rw [Over.Hom.rigidifiedPicardZeroFunctorPullback_ι_app]
  have hk := NatTrans.congr_app (rigidifiedPicardFunctorPullback_comp_rigidifiedPicardFunctorIso_hom
    (η[A].w.trans Over.tensorUnit_hom) (η[B].w.trans Over.tensorUnit_hom) k (Over.one_hom_left k))
    (op R)
  simp only [NatTrans.comp_app] at hk
  have hc := ConcreteCategory.congr_hom hk ((rigidifiedPicardZeroFunctorι _).app (op R) a)
  simp only [ConcreteCategory.comp_apply] at hc
  rw [hc]
  have hcomp := NatTrans.congr_app
    (relativePicardPresheafPullback_comp (Over.pullbackLeftHom (h ≫ g) v) k) (op R)
  simp only [NatTrans.comp_app] at hcomp
  have he (c : (relativePicardPresheaf B.hom).obj (op R)) := ConcreteCategory.congr_hom hcomp c
  simp only [ConcreteCategory.comp_apply] at he
  rw [← he]
  dsimp only [k]
  rw [pullbackLeftHom_comp_baseChangeMonoidCompIso_inv g v h, relativePicardPresheafPullback_comp,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact relativePicardPresheafBaseChangeIso_hom_app_comp f g h R _

private theorem relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheafOfMul
    {S S' X : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (g : S' ⟶ S) (T : (Over S')ᵒᵖ)
    (a : (relativePicardDegreeZeroFunctor (pullback.fst g f)).obj T) :
    (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app T
        ((relativePicardDegreeZeroToFppfSheafOfMul (pullback.fst g f)).app T a) =
      (relativePicardDegreeZeroToFppfSheafOfMul f).app ((Over.map g).op.obj T)
        ((relativePicardDegreeZeroFunctorBaseChangeIso f g).hom.app T a) := by
  rw [relativePicardDegreeZeroToFppfSheafOfMul_app_apply,
    relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheaf,
    relativePicardDegreeZeroAddPresheafBaseChangeIso_hom_app_addEquiv_ofMul,
    relativePicardDegreeZeroToFppfSheafOfMul_app_apply]

variable {S S' X : Scheme.{u}} {G P : Over S} {Q : Over S'} [MonObj G]
  {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [IsLocallyNoetherian P.left] [PreconnectedSpace P.left]
  [IsLocallyNoetherian Q.left] [PreconnectedSpace Q.left]
  (g : S' ⟶ S) (v : Over.mk f ⟶ G)
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ⋙
    forget CommGrpCat).RepresentableBy Q)

private theorem picardZeroPullback_baseChange_app (T : Over S')
    (a : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))).obj (op T)) :
    (relativePicardDegreeZeroFunctorBaseChangeIso f g).hom.app (op T)
        ((picardZeroPullback (f := pullback.fst g f) ⟨hQ⟩
          (Over.pullbackLeftHom g v)).app (op T) a) =
      (picardZeroPullback ⟨hP⟩ v).app (op ((Over.map g).obj T))
        ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op T) a) := by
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
  apply relativePicardDegreeZeroFunctorι_app_injective f (op ((Over.map g).obj T))
  rw [relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app,
    relativePicardDegreeZeroFunctorι_app_picardZeroPullback,
    relativePicardDegreeZeroFunctorι_app_picardZeroPullback]
  exact (relativePicardPresheafPullback_baseChange_app g v (op T)
    ((rigidifiedPicardFunctorIso (pullback.fst g G.hom) b hb).hom.app (op T) a')).trans
      (congrArg ((relativePicardPresheafPullback v).app _) hc)

variable [HasPicardComponent f 0]

/-- The comparison of the degree-zero Picard components carries the pullback along the
base-changed curve morphism to the base change of the original pullback. -/
@[reassoc]
theorem picardZeroPullbackMap_comp_picardComponentBaseChangeIso_hom :
    hQ.picardZeroPullbackMap (f := pullback.fst g f) (Over.pullbackLeftHom g v)
        (picardComponentZeroRepresentableBy (pullback.fst g f)) ≫
        (picardComponentBaseChangeIso f g 0).hom =
      (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom ≫
        (Over.pullback g).map
          (hP.picardZeroPullbackMap v (picardComponentZeroRepresentableBy f)) := by
  apply ((Over.mapPullbackAdj g).homEquiv Q (picardComponent f 0)).symm.injective
  apply (picardComponentZeroRepresentableBy f).homEquiv.injective
  rw [picardComponentZeroRepresentableBy_homEquiv_baseChange,
    Adjunction.homEquiv_naturality_right_symm,
    Functor.RepresentableBy.homEquiv_picardZeroPullbackMap,
    Functor.RepresentableBy.homEquiv_comp_picardZeroPullbackMap]
  have e := homEquiv'_rigidifiedPicardZeroBaseChangeIso_hom G g hP hQ
  -- The comparison evaluates via homEquiv', while the curve pullback uses homEquiv.
  change hP.homEquiv _ = _ at e
  rw [e, relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheafOfMul]
  exact congrArg ((relativePicardDegreeZeroToFppfSheafOfMul f).app _)
    (picardZeroPullback_baseChange_app g v hP hQ Q (hQ.homEquiv' (𝟙 Q)))

/-- After the canonical identifications for identity base change, pullback along the
base-changed curve morphism is the original pullback. -/
theorem picardZeroPullbackMap_comp_picardComponentBaseChangeIso_hom_id {I : Over S}
    [IsLocallyNoetherian I.left] [PreconnectedSpace I.left]
    (hI : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst (𝟙 S) G.hom)) ⋙
      forget CommGrpCat).RepresentableBy I) :
    hI.rigidifiedPicardZeroPullbackMap hP (baseChangeMonoidIdIso G).hom ≫
      hI.picardZeroPullbackMap (f := pullback.fst (𝟙 S) f) (Over.pullbackLeftHom (𝟙 S) v)
        (picardComponentZeroRepresentableBy (pullback.fst (𝟙 S) f)) ≫
      (picardComponentBaseChangeIso f (𝟙 S) 0).hom ≫ Over.pullbackId.hom.app _ =
    hP.picardZeroPullbackMap v (picardComponentZeroRepresentableBy f) := by
  rw [picardZeroPullbackMap_comp_picardComponentBaseChangeIso_hom_assoc (𝟙 S) v hP hI,
    Over.pullbackId.hom.naturality, reassoc_of% (rigidifiedPicardZeroBaseChangeIso_hom_id hP hI)]
  rw [Functor.id_map]

/-- Pullback along the iterated and direct base changes of a curve morphism agrees
in the direct pullback of the original degree-zero component. -/
theorem picardZeroPullbackMap_comp_picardComponentBaseChangeIso_hom_comp
    {S'' : Scheme.{u}} (h : S'' ⟶ S') {R D : Over S''}
    [IsLocallyNoetherian R.left] [PreconnectedSpace R.left]
    [IsLocallyNoetherian D.left] [PreconnectedSpace D.left]
    (hR : (rigidifiedPicardZeroFunctor
      (Over.mk (pullback.fst h (Over.mk (pullback.fst g G.hom)).hom)) ⋙
      forget CommGrpCat).RepresentableBy R)
    (hD : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst (h ≫ g) G.hom)) ⋙
      forget CommGrpCat).RepresentableBy D) :
    hD.rigidifiedPicardZeroPullbackMap hR (baseChangeMonoidCompIso (G := G) g h).inv ≫
      hD.picardZeroPullbackMap (f := pullback.fst (h ≫ g) f) (Over.pullbackLeftHom (h ≫ g) v)
        (picardComponentZeroRepresentableBy (pullback.fst (h ≫ g) f)) ≫
      (picardComponentBaseChangeIso f (h ≫ g) 0).hom =
    hR.picardZeroPullbackMap (f := pullback.fst h (pullback.fst g f))
        (Over.pullbackLeftHom h (Over.pullbackLeftHom g v))
        (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))) ≫
      (picardComponentBaseChangeIso (pullback.fst g f) h 0).hom ≫
      (Over.pullback h).map (picardComponentBaseChangeIso f g 0).hom ≫
      (Over.pullbackComp h g).inv.app (picardComponent f 0) := by
  apply ((Over.mapPullbackAdj (h ≫ g)).homEquiv R (picardComponent f 0)).symm.injective
  apply (cancel_epi ((Over.mapComp h g).inv.app R)).mp
  have hadj := Over.pullbackComp_homEquiv_symm g h R (picardComponent f 0)
    ((hR.picardZeroPullbackMap (f := pullback.fst h (pullback.fst g f))
        (Over.pullbackLeftHom h (Over.pullbackLeftHom g v))
        (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))) ≫
      (picardComponentBaseChangeIso (pullback.fst g f) h 0).hom) ≫
      (Over.pullback h).map (picardComponentBaseChangeIso f g 0).hom)
  simp only [Category.assoc] at hadj
  rw [← Category.assoc, hadj]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rw [Adjunction.homEquiv_naturality_right_symm]
  apply (picardComponentZeroRepresentableBy f).homEquiv.injective
  rw [Functor.RepresentableBy.homEquiv_comp,
    picardComponentZeroRepresentableBy_homEquiv_baseChange,
    picardComponentZeroRepresentableBy_homEquiv_baseChange,
    picardComponentZeroRepresentableBy_homEquiv_baseChange,
    Functor.RepresentableBy.homEquiv_comp_picardZeroPullbackMap,
    Functor.RepresentableBy.homEquiv_picardZeroPullbackMap]
  have hclass : hD.homEquiv (hD.rigidifiedPicardZeroPullbackMap hR
      (baseChangeMonoidCompIso (G := G) g h).inv) = _ :=
    hD.homEquiv'_rigidifiedPicardZeroPullbackMap hR (baseChangeMonoidCompIso (G := G) g h).inv
  rw [hclass, relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheafOfMul,
    relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheafOfMul]
  simp only [Functor.op_obj, unop_op]
  rw [relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheafOfMul]
  -- Move restriction past sheafification along the comparison of the two test schemes.
  let δ := ((Over.mapComp h g).inv.app R).op
  let σ := relativePicardDegreeZeroToFppfSheafOfMul f
  rw [← NatTrans.naturality_apply σ δ]
  apply congrArg (σ.app _)
  apply relativePicardDegreeZeroFunctorι_app_injective f
  have hι (a : (relativePicardDegreeZeroFunctor f).obj (op ((Over.map (h ≫ g)).obj R))) :
      (relativePicardDegreeZeroFunctorι f).app _
          (((relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat).map δ) a) =
        (relativePicardPresheaf f).map δ ((relativePicardDegreeZeroFunctorι f).app _ a) :=
    NatTrans.naturality_apply (relativePicardDegreeZeroFunctorι f) δ a
  rw [hι]
  simp only [Functor.comp_obj]
  rw [relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app
      f (h ≫ g),
    relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app f g,
    relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app
      (pullback.fst g f) h,
    relativePicardDegreeZeroFunctorι_app_picardZeroPullback,
    relativePicardDegreeZeroFunctorι_app_picardZeroPullback]
  exact relativePicardPresheafPullback_tower_app g v h R (hR.homEquiv' (𝟙 R))

/-- Suppose `v` is pointed and the degree-zero presheaf over the new base maps isomorphically
to its fppf sheafification. The base change of the original pullback map, transported through
the two comparisons, pulls the Poincaré bundle of the base-changed curve back to the pullback
of the universal bundle along the base-changed morphism, respecting the marked rigidification. -/
theorem exists_iso_pullback_rigidifiedPicardZeroUniversalBundle_baseChange_of_pointed
    {s : S ⟶ X} (hs : s ≫ f = 𝟙 S)
    (hv : s ≫ v.left = η[G].left)
    [IsIso (relativePicardDegreeZeroToFppfSheaf (pullback.fst g f))] :
    let s' := baseChangeSection f s hs (Over.mk g)
    let hs' := baseChangeSection_fst f s hs (Over.mk g)
    let v' := Over.pullbackLeftHom g v
    let hv' := baseChangeSection_comp_pullbackLeftHom_left g hs
      (η[G].w.trans Over.tensorUnit_hom) v hv
    let d := (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom ≫
      (Over.pullback g).map (hP.picardZeroPullbackMap v (picardComponentZeroRepresentableBy f)) ≫
        (picardComponentBaseChangeIso f g 0).inv
    Nonempty (RigidifiedIso
      (RigidifiedLineBundle.pullback
        ((baseChangeSection_comp_whiskerLeft_left hs'
          (η[Over.mk (pullback.fst g G.hom)].w.trans Over.tensorUnit_hom) v' hv' Q).trans
            (Category.id_comp _).symm) hQ.rigidifiedPicardZeroUniversalBundle)
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map _ s' hs' d)
        ((picardComponentZeroRepresentableBy (pullback.fst g f)).toRigidifiedPicardDegreeZero
          (f := pullback.fst g f) s' hs').degreeZeroPoincareLineBundle)) := by
  dsimp only
  have hd := picardZeroPullbackMap_comp_picardComponentBaseChangeIso_hom g v hP hQ
  rw [← reassoc_of% hd, Iso.hom_inv_id, Category.comp_id]
  exact hQ.exists_iso_pullback_rigidifiedPicardZeroUniversalBundle_of_pointed
    (f := pullback.fst g f) (baseChangeSection_fst f s hs (Over.mk g)) (Over.pullbackLeftHom g v)
    (baseChangeSection_comp_pullbackLeftHom_left g hs (η[G].w.trans Over.tensorUnit_hom) v hv)
    (picardComponentZeroRepresentableBy (pullback.fst g f))

section Jacobian

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

local notation "κ" => Spec.map (CommRingCat.ofHom (algebraMap _ _))

variable {Y : Scheme.{u}} {p : Y ⟶ Spec (.of k)}
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyConnected p]
  {A D : Over (Spec (.of k))} {E : Over (Spec (.of K))} [MonObj A]
  [IsLocallyNoetherian D.left] [PreconnectedSpace D.left]
  [IsLocallyNoetherian E.left] [PreconnectedSpace E.left]
  (i : Over.mk p ⟶ A)
  (hD : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy D)
  (hE : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst
    (Spec.map (CommRingCat.ofHom (algebraMap k K))) A.hom)) ⋙
    forget CommGrpCat).RepresentableBy E)

/-- Pullback to the Jacobian along a curve morphism commutes with extension of the
ground field, using the canonical Abelian variety comparison on the target. -/
@[reassoc]
theorem picardZeroPullbackMap_comp_jacobianBaseChangeIso_hom :
    hE.picardZeroPullbackMap (f := pullback.fst κ p) (Over.pullbackLeftHom κ i)
        (jacobianRepresentableBy (pullback.fst κ p)) ≫
        AbelianVariety.Hom.toOverHom (jacobianBaseChangeIso p K).hom =
      (rigidifiedPicardZeroBaseChangeIso A κ hD hE).hom ≫
        (Over.pullback κ).map (hD.picardZeroPullbackMap i (jacobianRepresentableBy p)) ≫
          eqToHom ((jacobian p).baseChange_toOver K).symm := by
  rw [← AbelianVariety.isoToOver_hom, isoToOver_jacobianBaseChangeIso]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, eqToHom_map, eqToHom_trans]
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  rw [picardZeroPullbackMap_comp_jacobian_toOver_assoc (q := pullback.fst φ p)
    (Over.pullbackLeftHom φ i) hE,
    picardZeroPullbackMap_comp_picardComponentBaseChangeIso_hom_assoc φ i hD hE,
    ← picardZeroPullbackMap_comp_jacobian_toOver i hD, Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]
  -- The remaining transport unfolds the slice object underlying the base-changed Jacobian.
  exact rfl

end Jacobian

end TauCeti.GroupScheme
