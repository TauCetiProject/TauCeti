/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.CategoryTheory.Whiskering
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Pullback
public import TauCeti.AlgebraicGeometry.Pullback.Over
public import TauCeti.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
public import TauCeti.CategoryTheory.Yoneda
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Zero

/-!
# Pullback of the degree-zero relative Picard sheaf

Every morphism between smooth proper families with geometrically connected curve
fibres pulls back degree-zero sections to degree-zero sections. This gives a
morphism of additive fppf sheaves and, when represented, a morphism of the
representing schemes. In particular this gives Picard pullback for finite flat
maps of curves, as used in modular Jacobian correspondences.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 7.3.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Functor (whiskerRight)
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X Y : Over S}

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
  [IsProper Y.hom] [SmoothOfRelativeDimension 1 Y.hom] [GeometricallyConnected Y.hom]

private lemma eulerDegree_pullback_baseChange_eq_zero {K : Type u} [Field K]
    (h : X ⟶ Y) (g : Spec (.of K) ⟶ S) (a : LineBundleClass (pullback g Y.hom)) :
    letI : (pullback g X.hom).Over (Spec (.of K)) := ⟨pullback.fst g X.hom⟩
    letI : (pullback g Y.hom).Over (Spec (.of K)) := ⟨pullback.fst g Y.hom⟩
    LineBundleClass.eulerDegree K a = 0 →
      LineBundleClass.eulerDegree K (LineBundleClass.pullback (Over.pullbackLeftMap g h) a) =
          0 := by
  let : (pullback g X.hom).Over (Spec (.of K)) := ⟨pullback.fst g X.hom⟩
  let : (pullback g Y.hom).Over (Spec (.of K)) := ⟨pullback.fst g Y.hom⟩
  have : (Over.pullbackLeftMap g h).IsOver (Spec (.of K)) := ⟨Over.pullbackLeftMap_fst g h⟩
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have := SmoothOfRelativeDimension.smooth 1 Y.hom
  have : IsIntegral (pullback g X.hom) :=
    GeometricallyIntegral.geometrically_isIntegral g _ _ (IsPullback.of_hasPullback g X.hom).flip
  have : IsIntegral (pullback g Y.hom) :=
    GeometricallyIntegral.geometrically_isIntegral g _ _ (IsPullback.of_hasPullback g Y.hom).flip
  have : IsProper (pullback g X.hom ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.fst g X.hom))
  have : IsProper (pullback g Y.hom ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.fst g Y.hom))
  have : SmoothOfRelativeDimension 1 (pullback g X.hom ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g X.hom))
  have : SmoothOfRelativeDimension 1 (pullback g Y.hom ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g Y.hom))
  exact LineBundleClass.eulerDegree_pullback_eq_zero K (Over.pullbackLeftMap g h) a

/-- Pullback along any morphism of the families preserves degree zero at a geometric
point of the parameter scheme. -/
theorem relativePicardFppfSheafFiberDegree_pullback_eq_zero {K : Type u} [Field K]
    [IsAlgClosed K] (h : X ⟶ Y) {T : (Over S)ᵒᵖ} (ξ : Spec (.of K) ⟶ T.unop.left)
    (σ : (relativePicardFppfSheaf Y.hom).obj.obj T)
    (hσ : relativePicardFppfSheafFiberDegree Y.hom ξ σ = 0) :
    relativePicardFppfSheafFiberDegree X.hom ξ
      ((relativePicardFppfSheafPullback h).hom.app T σ) = 0 := by
  let g := ξ ≫ T.unop.hom
  let φ : Over.mk g ⟶ T.unop := Over.homMk ξ
  have : CompactSpace ↥(pullback g X.hom) :=
    (quasiCompact_iff_compactSpace (pullback.fst g X.hom)).mp inferInstance
  have : QuasiSeparatedSpace ↥(pullback g X.hom) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst g X.hom)
  have : CompactSpace ↥(pullback g Y.hom) :=
    (quasiCompact_iff_compactSpace (pullback.fst g Y.hom)).mp inferInstance
  have : QuasiSeparatedSpace ↥(pullback g Y.hom) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst g Y.hom)
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed Y.hom g
    ((relativePicardFppfSheaf Y.hom).obj.map φ.op σ)
  have hb : (relativePicardToFppfSheaf X.hom).app (op (Over.mk g))
      (relativePicardAddPresheafMk X.hom _
        (LineBundleClass.pullback (Over.pullbackLeftMap g h) a)) =
      (relativePicardFppfSheaf X.hom).obj.map φ.op
        ((relativePicardFppfSheafPullback h).hom.app T σ) := by
    let T' := op (Over.mk g)
    have hmap : pullback.map T'.unop.hom X.hom T'.unop.hom Y.hom
        (𝟙 T'.unop.left) h.left (𝟙 S) (by simp) (by simp) =
        Over.pullbackLeftMap g h := by
      simpa only [T', unop_op, Over.mk_hom, Over.mk_left] using
        (Over.pullbackLeftMap_def g h).symm
    have hp := (relativePicardFppfSheafPullback_app_mk h T' a).symm
    rw [hmap] at hp
    refine hp.trans ?_
    rw [ha]
    exact NatTrans.naturality_apply (relativePicardFppfSheafPullback h).hom φ.op σ
  rw [relativePicardFppfSheafFiberDegree_eq_of_restrict_eq X.hom ξ _ _ hb,
    relativePicardFiberDegree_mk_eq_eulerDegree X.hom g]
  rw [relativePicardFppfSheafFiberDegree_eq_of_restrict_eq Y.hom ξ _ _ ha,
    relativePicardFiberDegree_mk_eq_eulerDegree Y.hom g] at hσ
  exact eulerDegree_pullback_baseChange_eq_zero h g a hσ

private def degreeZeroPullbackApp
    (h : X ⟶ Y)
    (T : (Over S)ᵒᵖ) (a : (relativePicardDegreeZeroFppfSheaf Y.hom).obj.obj T) :
    (relativePicardDegreeZeroFppfSheaf X.hom).obj.obj T :=
  let y := (relativePicardDegreeZeroFppfSheafIso Y.hom).hom.app T a
  (relativePicardDegreeZeroFppfSheafIso X.hom).inv.app T
    ⟨(relativePicardFppfSheafPullback h).hom.app T y.val, by
      apply (mem_relativePicardDegreeFppfSubfunctor_obj_iff X.hom _).mpr
      intro K _ _ ξ
      exact relativePicardFppfSheafFiberDegree_pullback_eq_zero h ξ y.val
        ((mem_relativePicardDegreeFppfSubfunctor_obj_iff Y.hom _).mp y.property K ξ)⟩

private lemma degreeZeroPullbackApp_ι
    (h : X ⟶ Y)
    (T : (Over S)ᵒᵖ) (a : (relativePicardDegreeZeroFppfSheaf Y.hom).obj.obj T) :
    (relativePicardDegreeZeroFppfSheafι X.hom).hom.app T (degreeZeroPullbackApp h T a) =
      (relativePicardFppfSheafPullback h).hom.app T
        ((relativePicardDegreeZeroFppfSheafι Y.hom).hom.app T a) := by
  rw [degreeZeroPullbackApp,
    relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafIso_inv_app]
  exact congrArg ((relativePicardFppfSheafPullback h).hom.app T)
    (relativePicardDegreeZeroFppfSheafIso_hom_app_val Y.hom a)

/-- A morphism of the families induces pullback on the degree-zero relative Picard
fppf sheaves, preserving the addition given by tensor product of line bundles. -/
def relativePicardDegreeZeroFppfSheafPullback (h : X ⟶ Y) :
    relativePicardDegreeZeroFppfSheaf Y.hom ⟶ relativePicardDegreeZeroFppfSheaf X.hom :=
  ⟨{
    app T := AddCommGrpCat.ofHom {
      toFun := degreeZeroPullbackApp h T
      map_zero' := by
        apply relativePicardDegreeZeroFppfSheafι_app_injective X.hom T
        rw [degreeZeroPullbackApp_ι, map_zero, map_zero, map_zero]
      map_add' a b := by
        apply relativePicardDegreeZeroFppfSheafι_app_injective X.hom T
        simp only [degreeZeroPullbackApp_ι, map_add] }
    naturality T T' φ := by
      ext a
      apply relativePicardDegreeZeroFppfSheafι_app_injective X.hom T'
      simp only [AddCommGrpCat.coe_comp, Function.comp_apply, AddCommGrpCat.hom_ofHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, degreeZeroPullbackApp_ι, NatTrans.naturality_apply]
  }⟩

/-- On sections, the inclusion of the degree-zero pullback is the pullback of the inclusion. -/
@[simp]
theorem relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafPullback
    (h : X ⟶ Y)
    (T : (Over S)ᵒᵖ) (a : (relativePicardDegreeZeroFppfSheaf Y.hom).obj.obj T) :
    (relativePicardDegreeZeroFppfSheafι X.hom).hom.app T
        ((relativePicardDegreeZeroFppfSheafPullback h).hom.app T a) =
      (relativePicardFppfSheafPullback h).hom.app T
        ((relativePicardDegreeZeroFppfSheafι Y.hom).hom.app T a) :=
  degreeZeroPullbackApp_ι h T a

/-- The degree-zero pullback agrees with the full relative Picard pullback under the inclusions. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroFppfSheafPullback_comp_ι (h : X ⟶ Y) :
    relativePicardDegreeZeroFppfSheafPullback h ≫ relativePicardDegreeZeroFppfSheafι X.hom =
      relativePicardDegreeZeroFppfSheafι Y.hom ≫ relativePicardFppfSheafPullback h := by
  ext T a
  exact relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafPullback h T a

/-- Pullback along the identity acts as the identity on the degree-zero Picard sheaf. -/
@[simp]
theorem relativePicardDegreeZeroFppfSheafPullback_id :
    relativePicardDegreeZeroFppfSheafPullback (𝟙 X) =
      𝟙 (relativePicardDegreeZeroFppfSheaf X.hom) := by
  apply (cancel_mono (relativePicardDegreeZeroFppfSheafι X.hom)).mp
  rw [relativePicardDegreeZeroFppfSheafPullback_comp_ι, relativePicardFppfSheafPullback_id,
    Category.comp_id, Category.id_comp]

/-- Pullback on degree-zero Picard sheaves reverses composition. -/
theorem relativePicardDegreeZeroFppfSheafPullback_comp {Z : Over S}
    [IsProper Z.hom] [SmoothOfRelativeDimension 1 Z.hom] [GeometricallyConnected Z.hom]
    (h : X ⟶ Y) (k : Y ⟶ Z) :
    relativePicardDegreeZeroFppfSheafPullback (h ≫ k) =
      relativePicardDegreeZeroFppfSheafPullback k ≫
        relativePicardDegreeZeroFppfSheafPullback h := by
  apply (cancel_mono (relativePicardDegreeZeroFppfSheafι X.hom)).mp
  rw [relativePicardDegreeZeroFppfSheafPullback_comp_ι, relativePicardFppfSheafPullback_comp,
    Category.assoc, relativePicardDegreeZeroFppfSheafPullback_comp_ι,
    relativePicardDegreeZeroFppfSheafPullback_comp_ι_assoc]

/-- When both degree-zero Picard sheaves are represented, their pullback is a morphism of
representing schemes over the common base. -/
def relativePicardDegreeZeroRepresentedPullback (h : X ⟶ Y) {P Q : Over S}
    (eP : ((relativePicardDegreeZeroFppfSheaf X.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy P)
    (eQ : ((relativePicardDegreeZeroFppfSheaf Y.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy Q)
    : Q ⟶ P :=
  eQ.homOfNatTrans eP (whiskerRight (relativePicardDegreeZeroFppfSheafPullback h).hom
    (forget AddCommGrpCat))

/-- The class of the represented pullback is the pullback of the universal degree-zero class. -/
@[simp↓]
theorem homEquiv_relativePicardDegreeZeroRepresentedPullback (h : X ⟶ Y) {P Q : Over S}
    (eP : ((relativePicardDegreeZeroFppfSheaf X.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy P)
    (eQ : ((relativePicardDegreeZeroFppfSheaf Y.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy Q)
    : eP.homEquiv (relativePicardDegreeZeroRepresentedPullback h eP eQ) =
      (relativePicardDegreeZeroFppfSheafPullback h).hom.app (op Q) (eQ.homEquiv (𝟙 Q)) :=
  eQ.homEquiv_homOfNatTrans eP
    (whiskerRight (relativePicardDegreeZeroFppfSheafPullback h).hom (forget AddCommGrpCat))

/-- On test points, the represented morphism computes pullback of degree-zero Picard sections. -/
@[simp↓]
theorem homEquiv_comp_relativePicardDegreeZeroRepresentedPullback (h : X ⟶ Y) {P Q T : Over S}
    (eP : ((relativePicardDegreeZeroFppfSheaf X.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy P)
    (eQ : ((relativePicardDegreeZeroFppfSheaf Y.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy Q)
    (a : T ⟶ Q) :
    eP.homEquiv (a ≫ relativePicardDegreeZeroRepresentedPullback h eP eQ) =
      (relativePicardDegreeZeroFppfSheafPullback h).hom.app (op T) (eQ.homEquiv a) :=
  eQ.homEquiv_comp_homOfNatTrans eP
    (whiskerRight (relativePicardDegreeZeroFppfSheafPullback h).hom (forget AddCommGrpCat)) a

/-- The representing morphism for pullback along the identity is the identity. -/
@[simp]
theorem relativePicardDegreeZeroRepresentedPullback_id {P : Over S}
    (e : ((relativePicardDegreeZeroFppfSheaf X.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy P) :
    relativePicardDegreeZeroRepresentedPullback (𝟙 X) e e = 𝟙 P := by
  rw [relativePicardDegreeZeroRepresentedPullback, relativePicardDegreeZeroFppfSheafPullback_id]
  exact e.homOfNatTrans_id

/-- Represented degree-zero pullback reverses composition. -/
theorem relativePicardDegreeZeroRepresentedPullback_comp {Z : Over S}
    [IsProper Z.hom] [SmoothOfRelativeDimension 1 Z.hom] [GeometricallyConnected Z.hom]
    (h : X ⟶ Y) (k : Y ⟶ Z) {P Q R : Over S}
    (eP : ((relativePicardDegreeZeroFppfSheaf X.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy P)
    (eQ : ((relativePicardDegreeZeroFppfSheaf Y.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy Q)
    (eR : ((relativePicardDegreeZeroFppfSheaf Z.hom).obj ⋙ forget AddCommGrpCat).RepresentableBy R)
    :
    relativePicardDegreeZeroRepresentedPullback (h ≫ k) eP eR =
      relativePicardDegreeZeroRepresentedPullback k eQ eR ≫
        relativePicardDegreeZeroRepresentedPullback h eP eQ := by
  simp only [relativePicardDegreeZeroRepresentedPullback,
    relativePicardDegreeZeroFppfSheafPullback_comp, ObjectProperty.FullSubcategory.comp_hom,
    Functor.whiskerRight_comp]
  exact eR.homOfNatTrans_comp eQ eP _ _

/-- Represented degree-zero pullback preserves the group laws transported from the sheaves. -/
theorem isMonHom_relativePicardDegreeZeroRepresentedPullback (h : X ⟶ Y) {P Q : Over S}
    (eP : ((relativePicardDegreeZeroFppfSheaf X.hom).obj ⋙
      forget AddCommGrpCat).RepresentableBy P)
    (eQ : ((relativePicardDegreeZeroFppfSheaf Y.hom).obj ⋙
      forget AddCommGrpCat).RepresentableBy Q) :
    letI := CommGrpObj.ofRepresentableBy P _
      (relativePicardDegreeZeroMulRepresentableBy X.hom eP)
    letI := CommGrpObj.ofRepresentableBy Q _
      (relativePicardDegreeZeroMulRepresentableBy Y.hom eQ)
    IsMonHom (relativePicardDegreeZeroRepresentedPullback h eP eQ) := by
  let ePm := relativePicardDegreeZeroMulRepresentableBy X.hom eP
  let eQm := relativePicardDegreeZeroMulRepresentableBy Y.hom eQ
  let α := whiskerRight (relativePicardDegreeZeroFppfSheafPullback h).hom
    ((AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat) ⋙ forget₂ GrpCat MonCat)
  have heq : eQm.homOfNatTrans ePm (whiskerRight α (forget MonCat)) =
      relativePicardDegreeZeroRepresentedPullback h eP eQ := by
    apply ePm.homEquiv.injective
    rw [eQm.homEquiv_homOfNatTrans]
    have hQ : eQm.homEquiv (𝟙 Q) = Multiplicative.ofAdd (eQ.homEquiv (𝟙 Q)) :=
      relativePicardDegreeZeroMulRepresentableBy_homEquiv' Y.hom eQ _
    have hP : ePm.homEquiv (relativePicardDegreeZeroRepresentedPullback h eP eQ) =
        Multiplicative.ofAdd (eP.homEquiv (relativePicardDegreeZeroRepresentedPullback h eP eQ)) :=
      relativePicardDegreeZeroMulRepresentableBy_homEquiv' X.hom eP _
    rw [hQ, hP]
    simp only [α, Functor.whiskerRight_app, Functor.comp_map]
    -- After forgetting to types, `AddCommGrpCat.toCommGrp.map f` is definitionally
    -- `Multiplicative.ofAdd ∘ f ∘ Multiplicative.toAdd`. On `ofAdd a` this is `ofAdd (f a)`.
    exact congrArg Multiplicative.ofAdd (homEquiv_relativePicardDegreeZeroRepresentedPullback
      h eP eQ).symm
  rw [← heq]
  exact eQm.isMonHom_homOfNatTrans ePm α

/-- Pullback on the canonical degree-zero Picard components is a group homomorphism. -/
instance isMonHom_picardComponentZero_pullback
    [HasPicardComponent X.hom 0] [HasPicardComponent Y.hom 0] (h : X ⟶ Y) :
    IsMonHom (relativePicardDegreeZeroRepresentedPullback h
      ((picardComponentRepresentableBy X.hom 0).ofIso
        (relativePicardDegreeZeroFppfSheafIso X.hom).symm)
      ((picardComponentRepresentableBy Y.hom 0).ofIso
        (relativePicardDegreeZeroFppfSheafIso Y.hom).symm)) := by
  have hm := isMonHom_relativePicardDegreeZeroRepresentedPullback h
    ((picardComponentRepresentableBy X.hom 0).ofIso
      (relativePicardDegreeZeroFppfSheafIso X.hom).symm)
    ((picardComponentRepresentableBy Y.hom 0).ofIso
      (relativePicardDegreeZeroFppfSheafIso Y.hom).symm)
  rw [← picardComponentZeroCommGrpObj_eq X.hom, ← picardComponentZeroCommGrpObj_eq Y.hom] at hm
  exact hm

section BaseChange

variable {S' : Scheme.{u}}

private theorem relativePicardDegreeZeroFppfSheafPullback_pullbackLeftHom_comp_ι
    (g : S' ⟶ S) (h : X ⟶ Y) :
    relativePicardDegreeZeroFppfSheafPullback (Over.pullbackLeftHom g h) ≫
        relativePicardDegreeZeroFppfSheafι (pullback.fst g X.hom) =
      relativePicardDegreeZeroFppfSheafι (pullback.fst g Y.hom) ≫
        relativePicardFppfSheafPullback (Over.pullbackLeftHom g h) := by
  simpa only [Over.mk_hom] using
    relativePicardDegreeZeroFppfSheafPullback_comp_ι (Over.pullbackLeftHom g h)

/-- The canonical base-change comparison commutes with pullback on degree-zero fppf sheaves. -/
@[reassoc]
theorem relativePicardDegreeZeroFppfSheafPullback_comp_baseChangeIso_hom
    (g : S' ⟶ S) (h : X ⟶ Y) :
    relativePicardDegreeZeroFppfSheafPullback (Over.pullbackLeftHom g h) ≫
        (relativePicardDegreeZeroFppfSheafBaseChangeIso X.hom g).hom =
      (relativePicardDegreeZeroFppfSheafBaseChangeIso Y.hom g).hom ≫
        ((Over.map g).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).map
          (relativePicardDegreeZeroFppfSheafPullback h) := by
  have := mono_sheafPushforwardContinuous_map_relativePicardDegreeZeroFppfSheafι X.hom g
  apply (cancel_mono (((Over.map g).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).map
      (relativePicardDegreeZeroFppfSheafι X.hom))).mp
  rw [Category.assoc, relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_comp_ι,
    ← Category.assoc, relativePicardDegreeZeroFppfSheafPullback_pullbackLeftHom_comp_ι,
    Category.assoc, relativePicardFppfSheafPullback_comp_baseChangeIso_hom g h,
    ← Category.assoc, ← relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_comp_ι (X := Y) g]
  simp only [Category.assoc, ← Functor.map_comp, relativePicardDegreeZeroFppfSheafPullback_comp_ι]

/-- On each test scheme, the pullback and base-change maps on degree-zero sections commute. -/
theorem relativePicardDegreeZeroFppfSheafPullback_comp_baseChangeIso_hom_apply
    (g : S' ⟶ S) (h : X ⟶ Y) (T : (Over S')ᵒᵖ)
    (c : (relativePicardDegreeZeroFppfSheaf (pullback.fst g Y.hom)).obj.obj T) :
    (relativePicardDegreeZeroFppfSheafBaseChangeIso X.hom g).hom.hom.app T
        ((relativePicardDegreeZeroFppfSheafPullback (Over.pullbackLeftHom g h)).hom.app T c) =
      (relativePicardDegreeZeroFppfSheafPullback h).hom.app ((Over.map g).op.obj T)
        ((relativePicardDegreeZeroFppfSheafBaseChangeIso Y.hom g).hom.hom.app T c) := by
  have hw := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun α ↦ α.hom)
      (relativePicardDegreeZeroFppfSheafPullback_comp_baseChangeIso_hom g h)) T) c
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Functor.sheafPushforwardContinuous_map_hom_app, AddCommGrpCat.comp_apply, Over.mk_hom] at hw
  exact hw

/-- A represented degree-zero Picard pullback agrees with base change of the original map. -/
theorem relativePicardDegreeZeroRepresentedPullback_baseChange
    (g : S' ⟶ S) (h : X ⟶ Y) {P Q : Over S}
    (eP : ((relativePicardDegreeZeroFppfSheaf X.hom).obj ⋙
      forget AddCommGrpCat).RepresentableBy P)
    (eQ : ((relativePicardDegreeZeroFppfSheaf Y.hom).obj ⋙
      forget AddCommGrpCat).RepresentableBy Q) :
    relativePicardDegreeZeroRepresentedPullback (Over.pullbackLeftHom g h)
        (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy X.hom g eP)
        (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy Y.hom g eQ) =
      (Over.pullback g).map (relativePicardDegreeZeroRepresentedPullback h eP eQ) := by
  let eP' := relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy X.hom g eP
  let eQ' := relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy Y.hom g eQ
  apply eP'.homEquiv.injective
  apply (AddCommGrpCat.mono_iff_injective _).mp
    (show Mono ((relativePicardDegreeZeroFppfSheafBaseChangeIso X.hom g).hom.hom.app _) by
      infer_instance)
  dsimp only [eP', eQ']
  let T := (Over.pullback g).obj Q
  rw [relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy_homEquiv X.hom g eP
      ((Over.pullback g).map (relativePicardDegreeZeroRepresentedPullback h eP eQ)),
    homEquiv_relativePicardDegreeZeroRepresentedPullback (Over.pullbackLeftHom g h) eP' eQ',
    relativePicardDegreeZeroFppfSheafPullback_comp_baseChangeIso_hom_apply,
    relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy_homEquiv]
  have hmap :
      ((Over.mapPullbackAdj g).homEquiv T P).symm
          ((Over.pullback g).map (relativePicardDegreeZeroRepresentedPullback h eP eQ)) =
        ((Over.mapPullbackAdj g).homEquiv T Q).symm (𝟙 T) ≫
          relativePicardDegreeZeroRepresentedPullback h eP eQ := by
    simpa only [Category.id_comp] using
      (Over.mapPullbackAdj g).homEquiv_naturality_right_symm (𝟙 T)
        (relativePicardDegreeZeroRepresentedPullback h eP eQ)
  exact (homEquiv_comp_relativePicardDegreeZeroRepresentedPullback h eP eQ _).symm.trans
    (congrArg eP.homEquiv hmap.symm)

end BaseChange

end TauCeti.AlgebraicGeometry
