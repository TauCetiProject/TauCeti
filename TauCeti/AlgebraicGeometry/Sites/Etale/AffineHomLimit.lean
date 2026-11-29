/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.AffinePseudofunctor
public import TauCeti.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.Sites.Descent.StageHom

import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Continuity of affine étale morphisms

The Hom weights for coherent base change of affine étale objects are pointwise colimits
over the stages of a cofiltered affine diagram. The proof compares the coherence
isomorphisms for étale base change with the scheme over-category pullbacks and applies
finite-presentation descent of morphisms and equality.

## References

* [Stacks Project, Lemma 32.10.1](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Lemma 59.51.2](https://stacks.math.columbia.edu/tag/0EYL)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

universe u

instance (S : Scheme.{u}) : EssentiallySmall.{u} S.AffineEtaleSource :=
  (essentiallySmall_congr S.affineEtaleSourceSpec.asEquivalence).mp inferInstance

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (d : X ⟶ Z) (h : a ≫ b = d)

/-- The étale composition comparison is the slice pullback comparison after forgetting. -/
private theorem smallEtaleBaseChangeComp_forget_app (U : Z.Etale) :
    (Etale.forget X).mapIso ((a.smallEtaleBaseChangeComp b d h.symm).app U) =
      ((Over.pullbackCompIsoOfEq h).symm.app ((Etale.forget Z).obj U)) := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · exact (a.smallEtaleBaseChangeComp_hom_app_left_fst_fst b d h.symm U).trans
        (Over.pullbackCompIsoOfEq_inv_app_left_fst_fst h ((Etale.forget Z).obj U)).symm
    · exact (a.smallEtaleBaseChangeComp_hom_app_left_fst_snd b d h.symm U).trans (by
        erw [Category.assoc, pullback.condition, ← Category.assoc,
          Over.pullbackCompIsoOfEq_inv_app_left_snd h ((Etale.forget Z).obj U)]
        rfl)
  · exact (a.smallEtaleBaseChangeComp_hom_app_left_snd b d h.symm U).trans
      (Over.pullbackCompIsoOfEq_inv_app_left_snd h ((Etale.forget Z).obj U)).symm

private lemma smallEtalePseudofunctor_mapComp'_eq :
    smallEtalePseudofunctor.mapComp' b.op.toLoc a.op.toLoc d.op.toLoc
      (by subst d; rfl) = Cat.Hom.isoMk (a.smallEtaleBaseChangeComp b d h.symm) := by
  subst d
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- Forgetting the étale property turns coherent pullback of maps into the comparison
used for pullbacks in the scheme over-category. -/
theorem smallEtalePullHom_forget_eq {U V : Z.Etale}
    (φ : b.smallEtaleBaseChange.obj U ⟶ b.smallEtaleBaseChange.obj V) :
    (Etale.forget X).map (pullHom (F := smallEtalePseudofunctor) φ a d d h h) =
      (Over.pullbackCompIsoOfEq h).inv.app ((Etale.forget Z).obj U) ≫
        (Over.pullback a).map ((Etale.forget Y).map φ) ≫
        (Over.pullbackCompIsoOfEq h).hom.app ((Etale.forget Z).obj V) := by
  unfold pullHom
  erw [smallEtalePseudofunctor_mapComp'_eq a b d h,
    Functor.map_comp, Functor.map_comp]
  exact congrArg₂ (· ≫ ·)
    (congrArg Iso.hom (smallEtaleBaseChangeComp_forget_app a b d h U))
    (congrArg (_ ≫ ·) (congrArg Iso.inv (smallEtaleBaseChangeComp_forget_app a b d h V)))

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry

universe u

/-- The inclusion of affine-source étale objects in the scheme over-category. -/
abbrev affineEtaleForgetOver (X : AffineScheme.{u}) :
    X.obj.AffineEtaleSource ⥤ Over X.obj :=
  X.obj.affineEtaleSource.ι ⋙ _root_.AlgebraicGeometry.Scheme.Etale.forget X.obj

private theorem affineEtaleInclusion_mapPullHom {X Z : AffineScheme.{u}} (g : X ⟶ Z)
    {U V : Z.obj.AffineEtaleSource}
    (φ : (affineEtalePseudofunctor.map g.op.toLoc).toFunctor.obj U ⟶
      (affineEtalePseudofunctor.map g.op.toLoc).toFunctor.obj V) :
    affineEtalePseudofunctorInclusion.mapPullHom φ = φ.hom := by
  erw [Pseudofunctor.StrongTrans.mapPullHom_def]
  -- The full-subcategory inclusion has identity naturality comparisons.
  change 𝟙 _ ≫ φ.hom ≫ 𝟙 _ = _
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The pullback of a morphism of affine étale objects, viewed in the scheme over-category. -/
theorem affineEtalePullHom_forget_eq {X Y Z : AffineScheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (d : X ⟶ Z) (h : a ≫ b = d) {U V : Z.obj.AffineEtaleSource}
    (φ : (affineEtalePseudofunctor.map b.op.toLoc).toFunctor.obj U ⟶
      (affineEtalePseudofunctor.map b.op.toLoc).toFunctor.obj V) :
    (affineEtaleForgetOver X).map (pullHom (F := affineEtalePseudofunctor) φ a d d h h) =
      (Over.pullbackCompIsoOfEq (show AffineScheme.forgetToScheme.map a ≫
        AffineScheme.forgetToScheme.map b = AffineScheme.forgetToScheme.map d by
          rw [← AffineScheme.forgetToScheme.map_comp, h])).inv.app
            ((affineEtaleForgetOver Z).obj U) ≫
        (Over.pullback (AffineScheme.forgetToScheme.map a)).map
          ((affineEtaleForgetOver Y).map φ) ≫
        (Over.pullbackCompIsoOfEq (show AffineScheme.forgetToScheme.map a ≫
          AffineScheme.forgetToScheme.map b = AffineScheme.forgetToScheme.map d by
            rw [← AffineScheme.forgetToScheme.map_comp, h])).hom.app
              ((affineEtaleForgetOver Z).obj V) := by
  have he := affineEtalePseudofunctorInclusion.mapPullHom_pullHom φ a d d h h
  erw [affineEtaleInclusion_mapPullHom d, affineEtaleInclusion_mapPullHom b] at he
  have hh := pullHom_toPseudofunctor_comp smallEtalePseudofunctor AffineScheme.forgetToScheme
    φ.hom a d d h h
  exact (congrArg ((_root_.AlgebraicGeometry.Scheme.Etale.forget X.obj).map)
    (he.trans hh)).trans
      (_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePullHom_forget_eq _ _ _ _ φ.hom)

section Limit

variable {I : Type u} [SmallCategory I] (D : I ⥤ AffineScheme.{u}) {c : Cone D} {i : I}
  (U V : (D.obj i).obj.AffineEtaleSource)

private noncomputable abbrev schemeDiagram := D ⋙ AffineScheme.forgetToScheme

private noncomputable abbrev schemeCone (c : Cone D) : Cone (schemeDiagram D) :=
  AffineScheme.forgetToScheme.mapCone c

private noncomputable abbrev stageOverObj (U : (D.obj i).obj.AffineEtaleSource) :=
  (affineEtaleForgetOver (D.obj i)).obj U

private theorem stageHomComparison_forget_eq (a : (Over i)ᵒᵖ)
    (f : ((affineEtalePseudofunctor.stageHomDiagram D U).obj a).obj V) :
    let e := Over.pullbackCompIsoOfEq ((schemeCone D c).w a.unop.hom)
    (affineEtaleForgetOver c.pt).map
        (((affineEtalePseudofunctor.stageHomComparison D U c).app a).app V f) =
      e.inv.app (stageOverObj D U) ≫
        (Over.pullback ((schemeCone D c).π.app a.unop.left)).map
          ((affineEtaleForgetOver (D.obj a.unop.left)).map f) ≫
        e.hom.app (stageOverObj D V) := by
  dsimp only
  erw [Pseudofunctor.stageHomComparison_app_apply, affineEtalePullHom_forget_eq]
  rfl

private theorem stageHomDiagram_map_apply {a b : (Over i)ᵒᵖ} (p : a ⟶ b)
    (f : ((affineEtalePseudofunctor.stageHomDiagram D U).obj a).obj V) :
    ((affineEtalePseudofunctor.stageHomDiagram D U).map p).app V f =
      pullHom (F := affineEtalePseudofunctor) f (D.map p.unop.left)
        (D.map b.unop.hom) (D.map b.unop.hom)
        (Over.w ((Over.post D).map p.unop)) (Over.w ((Over.post D).map p.unop)) := rfl

private theorem stageHomDiagram_map_forget_eq {a b : (Over i)ᵒᵖ} (p : a ⟶ b)
    (f : ((affineEtalePseudofunctor.stageHomDiagram D U).obj a).obj V) :
    let D₀ := schemeDiagram D
    let e := Over.pullbackCompIsoOfEq (show D₀.map p.unop.left ≫ D₀.map a.unop.hom =
      D₀.map b.unop.hom by rw [← D₀.map_comp, Over.w p.unop])
    (affineEtaleForgetOver (D.obj b.unop.left)).map
        (((affineEtalePseudofunctor.stageHomDiagram D U).map p).app V f) =
      e.inv.app (stageOverObj D U) ≫
        (Over.pullback (D₀.map p.unop.left)).map
          ((affineEtaleForgetOver (D.obj a.unop.left)).map f) ≫
        e.hom.app (stageOverObj D V) := by
  dsimp only
  erw [stageHomDiagram_map_apply D U V p f, affineEtalePullHom_forget_eq]
  rfl

variable [IsCofiltered I] (hc : IsLimit c)

include hc in
private theorem exists_stageHom_lift
    (m : (affineEtalePseudofunctor.coneHomWeight D U c).obj V) :
    ∃ (a : (Over i)ᵒᵖ) (f : ((affineEtalePseudofunctor.stageHomDiagram D U).obj a).obj V),
      m = ((affineEtalePseudofunctor.stageHomComparison D U c).app a).app V f := by
  let D₀ := schemeDiagram D
  let c₀ := schemeCone D c
  have hc₀ : IsLimit c₀ := isLimitOfPreserves AffineScheme.forgetToScheme hc
  have (j : I) : IsAffine (D₀.obj j) := inferInstanceAs (IsAffine (D.obj j).obj)
  have (j : I) : CompactSpace (D₀.obj j) := inferInstance
  have (j : I) : QuasiSeparatedSpace (D₀.obj j) := inferInstance
  have {j k : I} (g : j ⟶ k) : IsAffineHom (D₀.map g) := isAffineHom_of_isAffine _
  let OvU := stageOverObj D U
  let OvV := stageOverObj D V
  have : IsAffine OvU.left := U.property
  have : IsAffineHom OvU.hom := isAffineHom_of_isAffine _
  have hqc : QuasiCompact OvU.hom := inferInstance
  have hqs : QuasiSeparated OvU.hom := inferInstance
  have hfin : LocallyOfFinitePresentation OvV.hom := by
    have : Etale OvV.hom := V.obj.prop
    infer_instance
  let n : (Over.pullback (c₀.π.app i)).obj OvU ⟶
      (Over.pullback (c₀.π.app i)).obj OvV := (affineEtaleForgetOver c.pt).map m
  obtain ⟨j, g, hg⟩ := @IsLimit.exists_overPullback_map_comp_eq I _ _ D₀ _ c₀ hc₀ _ _
    i OvU OvV hqc hqs hfin n
  obtain ⟨r, hr⟩ := (Cone.liftsAlong_iff n g).1 hg
  let a : (Over i)ᵒᵖ := op (Over.mk g)
  let s : ((affineEtalePseudofunctor.stageHomDiagram D U).obj a).obj V :=
    (affineEtaleForgetOver (D.obj j)).preimage r
  refine ⟨a, s, ?_⟩
  apply (affineEtaleForgetOver c.pt).map_injective
  -- Fullness identifies the lifted arrow with a morphism in the affine étale fibre.
  have hS := (affineEtaleForgetOver (D.obj j)).map_preimage
    (X := (affineEtalePseudofunctor.map (D.map g).op.toLoc).toFunctor.obj U)
    (Y := (affineEtalePseudofunctor.map (D.map g).op.toLoc).toFunctor.obj V) r
  refine Eq.trans ?_ (stageHomComparison_forget_eq D U V a s).symm
  let e := Over.pullbackCompIsoOfEq (c₀.w g)
  -- The displayed comparison is the one in the over-category lift equation.
  change n = e.inv.app OvU ≫
    (Over.pullback (c₀.π.app j)).map ((affineEtaleForgetOver (D.obj j)).map s) ≫ e.hom.app OvV
  erw [hS, hr]
  exact (e.inv_hom_id_app_assoc OvU n).symm

include hc in
private theorem exists_stageHom_map_eq (a : (Over i)ᵒᵖ)
    (r s : ((affineEtalePseudofunctor.stageHomDiagram D U).obj a).obj V)
    (hrs : ((affineEtalePseudofunctor.stageHomComparison D U c).app a).app V r =
      ((affineEtalePseudofunctor.stageHomComparison D U c).app a).app V s) :
    ∃ (b : (Over i)ᵒᵖ) (p : a ⟶ b),
      ((affineEtalePseudofunctor.stageHomDiagram D U).map p).app V r =
        ((affineEtalePseudofunctor.stageHomDiagram D U).map p).app V s := by
  let D₀ := schemeDiagram D
  let c₀ := schemeCone D c
  have hc₀ : IsLimit c₀ := isLimitOfPreserves AffineScheme.forgetToScheme hc
  have (j : I) : IsAffine (D₀.obj j) := inferInstanceAs (IsAffine (D.obj j).obj)
  have (j : I) : CompactSpace (D₀.obj j) := inferInstance
  have {j k : I} (g : j ⟶ k) : IsAffineHom (D₀.map g) := isAffineHom_of_isAffine _
  let j := a.unop.left
  let q := a.unop.hom
  let A := stageOverObj D U
  let B := stageOverObj D V
  let OvU := (Over.pullback (D₀.map q)).obj A
  let OvV := (Over.pullback (D₀.map q)).obj B
  let r₀ : OvU ⟶ OvV := (affineEtaleForgetOver (D.obj j)).map r
  let s₀ : OvU ⟶ OvV := (affineEtaleForgetOver (D.obj j)).map s
  have heq : (Over.pullback (c₀.π.app j)).map r₀ = (Over.pullback (c₀.π.app j)).map s₀ := by
    let e := Over.pullbackCompIsoOfEq (c₀.w q)
    have he := (stageHomComparison_forget_eq D U V a r).symm.trans
      ((congrArg (affineEtaleForgetOver c.pt).map hrs).trans
        (stageHomComparison_forget_eq D U V a s))
    have : IsIso (e.hom.app B) := (e.app B).isIso_hom
    have : IsIso (e.inv.app A) := (e.app A).isIso_inv
    exact (cancel_mono (e.hom.app B)).mp ((cancel_epi (e.inv.app A)).mp he)
  have hqc : QuasiCompact OvU.hom := by
    have : IsAffine OvU.left :=
      ((affineEtalePseudofunctor.map (D.map q).op.toLoc).toFunctor.obj U).property
    have : IsAffineHom OvU.hom := isAffineHom_of_isAffine _
    infer_instance
  have hft : LocallyOfFiniteType OvV.hom := by
    have : Etale OvV.hom := ((affineEtalePseudofunctor.map (D.map q).op.toLoc).toFunctor.obj
      V).obj.prop
    infer_instance
  obtain ⟨k, g, hg⟩ := @IsLimit.exists_overPullback_map_eq_map I _ _ D₀ _ c₀ hc₀ _
    j OvU OvV hqc hft r₀ s₀ heq
  let p : Over.mk (g ≫ q) ⟶ a.unop := Over.homMk g rfl
  refine ⟨op (Over.mk (g ≫ q)), p.op, ?_⟩
  apply (affineEtaleForgetOver (D.obj k)).map_injective
  refine Eq.trans (stageHomDiagram_map_forget_eq D U V p.op r) (Eq.trans ?_
    (stageHomDiagram_map_forget_eq D U V p.op s).symm)
  exact congrArg (fun f ↦ (Over.pullbackCompIsoOfEq (D₀.map_comp g q).symm).inv.app A ≫
    f ≫ (Over.pullbackCompIsoOfEq (D₀.map_comp g q).symm).hom.app B) hg

/-- Morphisms of affine étale objects over the affine limit are the filtered colimit
of the stage Hom sets under coherent base change. -/
noncomputable def isColimitAffineEtaleStageHom :
    IsColimit (((evaluation _ _).obj V).mapCocone
      (affineEtalePseudofunctor.stageHomCocone D U c)) :=
  affineEtalePseudofunctor.isColimitStageHomCoconeAt D U c V
    (exists_stageHom_lift D U V hc) (exists_stageHom_map_eq D U V hc)

end Limit

end TauCeti.AlgebraicGeometry.Scheme
