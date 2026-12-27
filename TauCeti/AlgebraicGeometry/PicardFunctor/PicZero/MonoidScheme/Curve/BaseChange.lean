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
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.BaseChange.Naturality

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

variable {S S' X : Scheme.{u}} {G P : Over S} {Q : Over S'} [MonObj G]
  {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [IsLocallyNoetherian P.left] [PreconnectedSpace P.left]
  [IsLocallyNoetherian Q.left] [PreconnectedSpace Q.left]
  (g : S' ⟶ S) (v : Over.mk f ⟶ G)
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ⋙
    forget CommGrpCat).RepresentableBy Q)

/-- Pullback of translation-invariant rigidified classes to the degree-zero Picard presheaf
of the curve commutes with base change on every test scheme, before sheafification. -/
theorem picardZeroPullback_baseChange_app (T : Over S')
    (a : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))).obj (op T)) :
    (relativePicardDegreeZeroFunctorBaseChangeIso f g).hom.app (op T)
        ((picardZeroPullback (f := pullback.fst g f) ⟨hQ⟩
          (Over.pullbackLeftHom g v)).app (op T) a) =
      (picardZeroPullback ⟨hP⟩ v).app (op ((Over.map g).obj T))
        ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op T) a) := by
  apply relativePicardDegreeZeroFunctorι_app_injective f (op ((Over.map g).obj T))
  rw [relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app,
    relativePicardDegreeZeroFunctorι_app_picardZeroPullback,
    relativePicardDegreeZeroFunctorι_app_picardZeroPullback]
  exact relativePicardPresheafPullback_baseChange_rigidified g v T a

variable [HasPicardComponent f 0]

omit [IsLocallyNoetherian Q.left] [PreconnectedSpace Q.left] in
private theorem homEquiv_transported_picardZeroPullbackMap :
    let f' := pullback.fst g f
    let d := (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom ≫
      (Over.pullback g).map (hP.picardZeroPullbackMap v (picardComponentZeroRepresentableBy f)) ≫
        (picardComponentBaseChangeIso f g 0).inv
    let b := (relativePicardDegreeZeroFunctorBaseChangeIso f g).inv.app (op Q)
      ((picardZeroPullback ⟨hP⟩ v).app (op ((Over.map g).obj Q))
        ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op Q) (hQ.homEquiv' (𝟙 Q))))
    (picardComponentZeroRepresentableBy f').homEquiv d =
      (relativePicardDegreeZeroToFppfSheafOfMul f').app (op Q) b := by
  intro f' d b
  apply (ConcreteCategory.bijective_of_isIso
    ((relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op Q))).1
  rw [← picardComponentZeroRepresentableBy_homEquiv_baseChange f g d]
  dsimp only [d]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Adjunction.homEquiv_naturality_right_symm,
    Functor.RepresentableBy.homEquiv_comp_picardZeroPullbackMap,
    relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheafOfMul]
  dsimp only [b]
  have he := homEquiv'_rigidifiedPicardZeroBaseChangeIso_hom G g hP hQ
  -- These evaluations differ only by the identification with the underlying group.
  change hP.homEquiv _ = _ at he
  rw [Iso.inv_hom_id_app_apply, he]
  rfl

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
  apply (Iso.eq_comp_inv (picardComponentBaseChangeIso f g 0)).mp
  apply (picardComponentZeroRepresentableBy (pullback.fst g f)).homEquiv.injective
  rw [Functor.RepresentableBy.homEquiv_picardZeroPullbackMap, Category.assoc,
    homEquiv_transported_picardZeroPullbackMap g v hP hQ]
  rw [← picardZeroPullback_baseChange_app g v hP hQ Q (hQ.homEquiv' (𝟙 Q)),
    Iso.hom_inv_id_app_apply]
  rfl

/-- After the canonical identifications for identity base change, pullback along the
base-changed curve morphism is the original pullback. -/
@[reassoc (attr := simp)]
theorem picardZeroPullbackMap_comp_picardComponentBaseChangeIso_hom_id {I : Over S}
    [IsLocallyNoetherian I.left] [PreconnectedSpace I.left]
    (hI : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst (𝟙 S) G.hom)) ⋙
      forget CommGrpCat).RepresentableBy I) :
    hI.rigidifiedPicardZeroPullbackMap hP (Over.pullbackLeftIdIso G).hom ≫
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
    hD.rigidifiedPicardZeroPullbackMap hR (Over.pullbackLeftCompIso g h G).inv ≫
      hD.picardZeroPullbackMap (f := pullback.fst (h ≫ g) f) (Over.pullbackLeftHom (h ≫ g) v)
        (picardComponentZeroRepresentableBy (pullback.fst (h ≫ g) f)) ≫
      (picardComponentBaseChangeIso f (h ≫ g) 0).hom =
    hR.picardZeroPullbackMap (f := pullback.fst h (pullback.fst g f))
        (Over.pullbackLeftHom h (Over.pullbackLeftHom g v))
        (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))) ≫
      (picardComponentBaseChangeIso (pullback.fst g f) h 0).hom ≫
      (Over.pullback h).map (picardComponentBaseChangeIso f g 0).hom ≫
      (Over.pullbackComp h g).inv.app (picardComponent f 0) := by
  rw [Functor.RepresentableBy.rigidifiedPicardZeroPullbackMap_comp_picardZeroPullbackMap_assoc,
    Over.pullbackLeftHom_comp_pullbackLeftCompIso_inv]
  apply ((Over.mapPullbackAdj (h ≫ g)).homEquiv R (picardComponent f 0)).symm.injective
  apply (cancel_epi ((Over.mapComp h g).inv.app R)).mp
  have hadj := Over.pullbackComp_homEquiv_symm g h R (picardComponent f 0)
    ((hR.picardZeroPullbackMap (f := pullback.fst h (pullback.fst g f))
        (Over.pullbackLeftHom h (Over.pullbackLeftHom g v))
        (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))) ≫
      (picardComponentBaseChangeIso (pullback.fst g f) h 0).hom) ≫
      (Over.pullback h).map (picardComponentBaseChangeIso f g 0).hom)
  simp only [Category.assoc] at hadj ⊢
  rw [hadj]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rw [Adjunction.homEquiv_naturality_right_symm]
  apply (picardComponentZeroRepresentableBy f).homEquiv.injective
  rw [Functor.RepresentableBy.homEquiv_comp, picardComponentZeroRepresentableBy_homEquiv_baseChange,
    picardComponentZeroRepresentableBy_homEquiv_baseChange,
    picardComponentZeroRepresentableBy_homEquiv_baseChange,
    Functor.RepresentableBy.homEquiv_picardZeroPullbackMap,
    Functor.RepresentableBy.homEquiv_picardZeroPullbackMap]
  rw [relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheafOfMul,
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
  exact relativePicardPresheafPullback_tower_app g v h R _

omit [IsLocallyNoetherian Q.left] [PreconnectedSpace Q.left] in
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
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap _ s' hs' d)
        ((picardComponentZeroRepresentableBy (pullback.fst g f)).toRigidifiedPicardDegreeZero
          (f := pullback.fst g f) s' hs').degreeZeroPoincareLineBundle)) := by
  intro s' hs' v' hv' d
  let f' := pullback.fst g f
  let A := Over.mk (pullback.fst g G.hom)
  let J' := picardComponentZeroRepresentableBy f'
  let a := hQ.homEquiv' (𝟙 Q)
  let b := (relativePicardDegreeZeroFunctorBaseChangeIso f g).inv.app (op Q)
    ((picardZeroPullback ⟨hP⟩ v).app (op ((Over.map g).obj Q))
      ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op Q) a))
  have hb := (relativePicardDegreeZeroFunctorBaseChangeIso f g).inv_hom_id_app_apply (op Q)
    ((picardZeroPullback ⟨hP⟩ v).app (op ((Over.map g).obj Q))
      ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op Q) a))
  have hd : J'.homEquiv d = (relativePicardDegreeZeroToFppfSheafOfMul f').app (op Q) b :=
    homEquiv_transported_picardZeroPullbackMap g v hP hQ
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [hQ.mk_pullback_rigidifiedPicardZeroUniversalBundle_of_pointed hs' v' hv',
    Functor.RepresentableBy.mk_pullback_degreeZeroPoincareLineBundle,
    Functor.RepresentableBy.toRigidifiedPicardDegreeZero_homEquiv_apply, hd,
    rigidifiedPicardDegreeZeroFppfIsoOfMul_inv_app_toFppfSheafOfMul,
    relativePicardDegreeZeroToRigidified_comp_rigidifiedPicardDegreeZeroFunctorι_app_apply]
  apply (ConcreteCategory.bijective_of_isIso
    ((rigidifiedPicardFunctorIso f' s' hs').hom.app (op Q))).1
  rw [Iso.inv_hom_id_app_apply]
  apply (ConcreteCategory.bijective_of_isIso
    ((relativePicardPresheafBaseChangeIso f g).hom.app (op Q))).1
  rw [← relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app,
    hb, relativePicardDegreeZeroFunctorι_app_picardZeroPullback]
  have hc := rigidifiedPicardFunctorPullback_comp_rigidifiedPicardFunctorIso_hom
    hs' (η[A].w.trans Over.tensorUnit_hom) v' hv'
  have hca := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op Q))
    ((rigidifiedPicardZeroFunctorι A).app (op Q) a)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hca
  exact (congrArg ((relativePicardPresheafBaseChangeIso f g).hom.app (op Q)) hca).trans
    (relativePicardPresheafPullback_baseChange_rigidified g v Q a)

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
