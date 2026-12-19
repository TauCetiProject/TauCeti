/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over.Opposite
public import TauCeti.CategoryTheory.Elements.WeightedPresheaf
public import TauCeti.CategoryTheory.Elements.FilteredColimit
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.CategoryTheory.Sites.Descent.PresheafHomMap
public import Mathlib.CategoryTheory.Limits.Types.Filtered

import Mathlib.CategoryTheory.Filtered.Final

/-!
# Hom weights of an inverse system of fibres

For a pseudofunctor to categories and an object in one stage, base change along a cone
gives a cocone of Hom weights on the slice over that stage. The pointwise colimit criterion
uses descent of morphisms and descent of equality at a common later stage.

For a fixed source stage `i`, reindexing this cocone along the equivalence
`(Over.opEquivOpUnder i).symm.rightOp : Under i ≌ (Over (op i))ᵒᵖ` gives the Hom cocone on
`Under i`, the row of arrows leaving `i`. Weighting it by one fixed
coefficient presheaf gives a cocone of weighted colimits on that row, and it is colimiting
whenever the row Hom cocone is pointwise colimiting. This fixed-source row is an ingredient
of the varying-stage section comparison of Lemma 7.18.4 below, not that comparison itself.

* [Stacks Project, Lemma 7.18.3](https://stacks.math.columbia.edu/tag/0A35)
* [Stacks Project, Lemma 7.18.4](https://stacks.math.columbia.edu/tag/09YN)
-/

public section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite

namespace CategoryTheory.Pseudofunctor

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] {I : Type u'} [Category.{v'} I]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}) (D : I ⥤ C) {i : I}
  (U : F.obj (.mk (op (D.obj i))))

/-- The Hom functors between the base changes of an object at stage `i` and other stage objects. -/
abbrev stageHomDiagram :
    (Over i)ᵒᵖ ⥤ (F.obj (.mk (op (D.obj i)))) ⥤ Type w :=
  (Over.post (X := i) D).op ⋙ (F.presheafHomFunctor U).flip

open LocallyDiscreteOpToCat

/-- A transition in the stage Hom diagram pulls back the source morphism
along the corresponding arrow in the over-category. -/
theorem stageHomDiagram_map_apply (V : F.obj (.mk (op (D.obj i)))) {a b : (Over i)ᵒᵖ} (p : a ⟶ b)
    (f : ((F.stageHomDiagram D U).obj a).obj V) :
    ((F.stageHomDiagram D U).map p).app V f =
      pullHom (F := F) f (D.map p.unop.left)
        (D.map b.unop.hom) (D.map b.unop.hom)
        (Over.w ((Over.post D).map p.unop)) (Over.w ((Over.post D).map p.unop)) := rfl

/-- The Hom functor from the base change of `U` to the base changes of the other objects. -/
abbrev coneHomWeight (c : Cone D) :
    (F.obj (.mk (op (D.obj i)))) ⥤ Type w :=
  (F.map (c.π.app i).op.toLoc).toFunctor ⋙
    coyoneda.obj (op ((F.map (c.π.app i).op.toLoc).toFunctor.obj U))

/-- The comparison from stagewise Hom weights to the Hom weight at the cone point. -/
def stageHomComparison (c : Cone D) :
    F.stageHomDiagram D U ⟶ (Functor.const _).obj (F.coneHomWeight D U c) where
  app a :=
    { app V := TypeCat.ofHom fun g ↦
        pullHom g (c.π.app a.unop.left) (c.π.app i) (c.π.app i)
          (c.w a.unop.hom) (c.w a.unop.hom)
      naturality V V' f := by
        ext g
        -- The Hom-family action in the target variable is postcomposition after base change.
        have hmap : ((F.stageHomDiagram D U).obj a).map f g =
            g ≫ (F.map (D.map a.unop.hom).op.toLoc).toFunctor.map f :=
          F.presheafHomPostcomp_app_apply U f ((Over.post (X := i) D).op.obj a) g
        change pullHom (((F.stageHomDiagram D U).obj a).map f g)
            (c.π.app a.unop.left) (c.π.app i) (c.π.app i)
            (c.w a.unop.hom) (c.w a.unop.hom) =
          pullHom g (c.π.app a.unop.left) (c.π.app i) (c.π.app i)
            (c.w a.unop.hom) (c.w a.unop.hom) ≫
            (F.map (c.π.app i).op.toLoc).toFunctor.map f
        rw [hmap]
        erw [pullHom_comp _ _ _ _ _ _ (c.w a.unop.hom) (c.w a.unop.hom) (c.w a.unop.hom),
          pullHom_map] }
  naturality a b q := by
    ext V g
    -- The stage transition pulls back the Hom along the image of the slice morphism.
    change pullHom (pullHom g (D.map q.unop.left) (D.map b.unop.hom) (D.map b.unop.hom)
        (Over.w ((Over.post D).map q.unop)) (Over.w ((Over.post D).map q.unop)))
      (c.π.app b.unop.left) (c.π.app i) (c.π.app i)
      (c.w b.unop.hom) (c.w b.unop.hom) =
        pullHom g (c.π.app a.unop.left) (c.π.app i) (c.π.app i)
          (c.w a.unop.hom) (c.w a.unop.hom)
    erw [pullHom_pullHom]
    congr 1
    exact c.w q.unop.left

/-- The Hom weight at the cone point, with its comparisons from the stages. -/
abbrev stageHomCocone (c : Cone D) : Cocone (F.stageHomDiagram D U) :=
  Cocone.mk (F.coneHomWeight D U c) (F.stageHomComparison D U c)

/-- The comparison pulls back stage morphisms along the corresponding cone leg. -/
theorem stageHomComparison_app_apply (c : Cone D) (a : (Over i)ᵒᵖ)
    (V : F.obj (.mk (op (D.obj i)))) (g : ((F.stageHomDiagram D U).obj a).obj V) :
    ((F.stageHomComparison D U c).app a).app V g =
      pullHom g (c.π.app a.unop.left) (c.π.app i) (c.π.app i)
        (c.w a.unop.hom) (c.w a.unop.hom) := by
  unfold stageHomComparison
  rfl

/-- The Hom-weight comparison commutes with precomposition by an arrow at the original
stage. This permits varying the object at which the Kan extension is evaluated. -/
theorem stageHomComparison_precomp (c : Cone D) {U' : F.obj (.mk (op (D.obj i)))}
    (f : U' ⟶ U) (a : (Over i)ᵒᵖ) (V : F.obj (.mk (op (D.obj i))))
    (g : ((F.stageHomDiagram D U).obj a).obj V) :
    ((F.stageHomComparison D U' c).app a).app V
        ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.map f ≫ g) =
      (F.map (c.π.app i).op.toLoc).toFunctor.map f ≫
        ((F.stageHomComparison D U c).app a).app V g := by
  erw [F.stageHomComparison_app_apply, F.stageHomComparison_app_apply]
  erw [pullHom_comp _ _ _ _ _ _ (c.w a.unop.hom) (c.w a.unop.hom) (c.w a.unop.hom),
    pullHom_map]

/-- The stage Hom weights form a contravariant functor in the evaluation object. -/
abbrev stageHomInSource : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤
    (Over i)ᵒᵖ ⥤ (F.obj (.mk (op (D.obj i)))) ⥤ Type w :=
  Functor.curry.obj (F.presheafHomBifunctor (D.obj i)) ⋙ CategoryTheory.flipFunctor _ _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (Over.post (X := i) D).op

private def stageHomInSourceFiberIso (U : F.obj (.mk (op (D.obj i)))) (a : (Over i)ᵒᵖ) :
    ((F.stageHomInSource D).obj (op U)).obj a ≅ (F.stageHomDiagram D U).obj a :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {V V'} f ↦ by
    -- Currying inserts the identity on the source, so the bifunctor action is postcomposition.
    have h := F.presheafHomMap_id_left U f
    change (F.presheafHomMap (𝟙 U) f).app ((Over.post (X := i) D).op.obj a) ≫ 𝟙 _ =
      𝟙 _ ≫ (F.presheafHomPostcomp U f).app ((Over.post (X := i) D).op.obj a)
    erw [h, Category.comp_id])

private def stageHomInSourceIso (U : F.obj (.mk (op (D.obj i)))) :
    (F.stageHomInSource D).obj (op U) ≅ F.stageHomDiagram D U :=
  NatIso.ofComponents (F.stageHomInSourceFiberIso D U) (fun {a b} f ↦ by
    apply NatTrans.ext
    funext V
    -- Both stage maps use the same pullback on Hom sets. The two component maps
    -- from the fibre comparisons are identities on these Hom sets.
    change ((F.stageHomDiagram D U).map f).app V ≫ 𝟙 _ =
      𝟙 _ ≫ ((F.stageHomDiagram D U).map f).app V
    rw [Category.comp_id, Category.id_comp])

/-- The limit Hom weight, contravariant in the chosen evaluation object. -/
abbrev coneHomInSource (c : Cone D) : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤
    (F.obj (.mk (op (D.obj i)))) ⥤ Type w :=
  (F.map (c.π.app i).op.toLoc).toFunctor.op ⋙ coyoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (F.map (c.π.app i).op.toLoc).toFunctor

/-- The stage-to-limit comparison of Hom weights as a cocone of bifunctors. -/
def stageHomInSourceCocone (c : Cone D) : Cocone (F.stageHomInSource D (i := i)).flip where
  pt := F.coneHomInSource D (i := i) c
  ι :=
    { app a :=
        { app U := (F.stageHomInSourceFiberIso D U.unop a).hom ≫
            (F.stageHomComparison D U.unop c).app a
          naturality U U' f := by
            ext V g
            -- At the target object V, currying inserts its identity map in the bifunctor.
            -- The fibre comparisons are identity functions on the underlying Hom sets.
            change ((F.stageHomComparison D U'.unop c).app a).app V
                ((F.presheafHomMap f.unop (𝟙 V)).app ((Over.post (X := i) D).op.obj a) g) =
              (F.map (c.π.app i).op.toLoc).toFunctor.map f.unop ≫
                ((F.stageHomComparison D U.unop c).app a).app V g
            erw [F.presheafHomMap_app_apply, Functor.map_id, Category.comp_id]
            exact F.stageHomComparison_precomp D U.unop c f.unop a V g }
      naturality a b q := by
        apply NatTrans.ext
        funext U
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro g
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app ((F.stageHomComparison D U.unop c).naturality q) V) g }

/-- At an index over `i`, the corresponding Hom weight is given by base change along that index. -/
def stageHomDiagramObjIso (a : (Over i)ᵒᵖ) :
    (F.stageHomDiagram D U).obj a ≅
      (F.map (D.map a.unop.hom).op.toLoc).toFunctor ⋙
        coyoneda.obj (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {V V'} f ↦ by
    apply ConcreteCategory.hom_ext
    intro g
    exact F.presheafHomPostcomp_app_apply U f ((Over.post (X := i) D).op.obj a) g)

/-- The stage identification sends each morphism to the same morphism in the Hom weight. -/
@[simp]
theorem stageHomDiagramObjIso_hom_app_apply (a : (Over i)ᵒᵖ)
    (V : F.obj (.mk (op (D.obj i)))) (g : ((F.stageHomDiagram D U).obj a).obj V) :
    dsimp% only [Functor.comp_obj, Functor.op_obj, Over.post_obj, Functor.flip_obj_obj,
      yoneda_obj_obj]
      (((F.stageHomDiagramObjIso D U a).hom.app V) g = g) :=
  (rfl)

/-- The inverse stage identification keeps the underlying morphism. -/
@[simp]
theorem stageHomDiagramObjIso_inv_app_apply (a : (Over i)ᵒᵖ)
    (V : F.obj (.mk (op (D.obj i)))) (g : ((F.stageHomDiagram D U).obj a).obj V) :
    dsimp% only [Functor.comp_obj, Functor.op_obj, Over.post_obj, Functor.flip_obj_obj,
      yoneda_obj_obj]
      (((F.stageHomDiagramObjIso D U a).inv.app V) g = g) :=
  (rfl)

/-- The bifunctor at one later stage is the Hom weight of that stage's base-change functor. -/
def stageHomInSourceObjIso (a : (Over i)ᵒᵖ) :
    (F.stageHomInSource D).flip.obj a ≅
      (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op ⋙ coyoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj (F.map (D.map a.unop.hom).op.toLoc).toFunctor :=
  NatIso.ofComponents (fun U ↦ F.stageHomInSourceFiberIso D U.unop a ≪≫
    F.stageHomDiagramObjIso D U.unop a) (fun {U U'} f ↦ by
    ext V g
    -- The weight comparison is the identity on the underlying Hom type.
    change (F.presheafHomMap f.unop (𝟙 V)).app ((Over.post (X := i) D).op.obj a) g =
      (F.map (D.map a.unop.hom).op.toLoc).toFunctor.map f.unop ≫ g
    erw [F.presheafHomMap_app_apply, Functor.map_id, Category.comp_id]
    rfl)

/-- The forward stage comparison preserves the underlying Hom element. -/
@[simp]
theorem stageHomInSourceObjIso_hom_app_apply (a : (Over i)ᵒᵖ)
    (U V : F.obj (.mk (op (D.obj i))))
    (g : (((F.stageHomInSource D).flip.obj a).obj (op U)).obj V) :
    dsimp% only [Functor.flip_obj_obj, Functor.comp_obj, flipFunctor_obj,
      Functor.whiskeringLeft_obj_obj, Functor.op_obj, Over.post_obj,
      Functor.curry_obj_obj_obj, yoneda_obj_obj]
      (((((F.stageHomInSourceObjIso D a).hom.app (op U)).app V) g) = g) :=
  (rfl)

/-- The inverse stage comparison preserves the underlying Hom element. -/
@[simp]
theorem stageHomInSourceObjIso_inv_app_apply (a : (Over i)ᵒᵖ)
    (U V : F.obj (.mk (op (D.obj i))))
    (g : (((F.stageHomInSource D).flip.obj a).obj (op U)).obj V) :
    dsimp% only [Functor.flip_obj_obj, Functor.comp_obj, flipFunctor_obj,
      Functor.whiskeringLeft_obj_obj, Functor.op_obj, Over.post_obj,
      Functor.curry_obj_obj_obj, yoneda_obj_obj]
      (((((F.stageHomInSourceObjIso D a).inv.app (op U)).app V) g) = g) :=
  (rfl)

/-- Descent of morphisms and of their same-stage equality make the Hom cocone pointwise
colimiting. The index is the cofiltered category of stages over `i`, taken oppositely. -/
noncomputable def isColimitStageHomCoconeAt [IsCofilteredOrEmpty I] (c : Cone D)
    (V : F.obj (.mk (op (D.obj i))))
    (descends : ∀ g : (F.coneHomWeight D U c).obj V,
      ∃ (a : (Over i)ᵒᵖ) (f : ((F.stageHomDiagram D U).obj a).obj V),
        g = ((F.stageHomComparison D U c).app a).app V f)
    (equalAtStage : ∀ (a : (Over i)ᵒᵖ) (f g : ((F.stageHomDiagram D U).obj a).obj V),
      ((F.stageHomComparison D U c).app a).app V f =
        ((F.stageHomComparison D U c).app a).app V g →
      ∃ (b : (Over i)ᵒᵖ) (p : a ⟶ b),
        ((F.stageHomDiagram D U).map p).app V f = ((F.stageHomDiagram D U).map p).app V g) :
    IsColimit (((evaluation _ _).obj V).mapCocone (F.stageHomCocone D U c)) :=
  Types.FilteredColimit.isColimitOf' _ _ descends equalAtStage

section KanExtension

open Functor.Elements

variable {A : Type*} [Category* A]
  [∀ a, HasColimitsOfShape (oppositeDiagram (F.stageHomDiagram D U) |>.obj a) A]

section Natural

variable [∀ W : (F.obj (.mk (op (D.obj i)))) ⥤ Type w,
  HasColimitsOfShape W.Elementsᵒᵖ A]

/-- The later-stage diagram of presheaves on the chosen initial stage, with the limit
Hom weight providing the cocone point. -/
noncomputable abbrev stageWeightedPresheafCocone (c : Cone D)
    (P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A) :=
  ((Functor.whiskeringRight _ _ _).obj (colimitWithWeight P)).mapCocone
    (F.stageHomInSourceCocone D (i := i) c)

/-- If the geometric Hom weights are pointwise colimits, the weighted presheaf
comparison is a colimit on the entire original stage. -/
noncomputable def isColimitStageWeightedPresheafCocone (c : Cone D)
    (P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A)
    (h : ∀ U V : F.obj (.mk (op (D.obj i))),
      IsColimit (((evaluation _ _).obj V).mapCocone (F.stageHomCocone D U c))) :
    IsColimit (F.stageWeightedPresheafCocone D (i := i) c P) := by
  apply evaluationJointlyReflectsColimits
  intro U
  let e := F.stageHomInSourceIso D U.unop
  let t := F.stageHomCocone D U.unop c
  let t' := (Cocone.precompose e.hom).obj t
  apply isColimitMapCoconeColimitWithWeight P t'
  intro V
  let ev := (evaluation (F.obj (.mk (op (D.obj i)))) (Type w)).obj V
  let eV := Functor.isoWhiskerRight e ev
  let tV := ev.mapCocone t
  exact (IsColimit.precomposeHomEquiv eV tV).symm (h U.unop V)

/-- At a later stage the weighted presheaf is the pullback Kan extension
restricted again along that stage's base-change functor. -/
noncomputable def stageWeightedPresheafObjIso
    (P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A) (a : (Over i)ᵒᵖ)
    {E : Functor.LeftExtension (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op P}
    (hE : E.IsPointwiseLeftKanExtension)
    [∀ X, HasColimit (CostructuredArrow.proj (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op
      (op X) ⋙ P)] :
    (F.stageHomInSource D (i := i)).flip.obj a ⋙ colimitWithWeight P ≅
      (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op ⋙ E.right :=
  Functor.isoWhiskerRight (F.stageHomInSourceObjIso D a) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (E.weightedPresheafIso hE)

/-- At the limit the weighted presheaf is the pullback Kan extension restricted to
the chosen stage along the cone leg. -/
noncomputable def stageWeightedPresheafPointIso (c : Cone D)
    (P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A)
    {E : Functor.LeftExtension (F.map (c.π.app i).op.toLoc).toFunctor.op P}
    (hE : E.IsPointwiseLeftKanExtension)
    [∀ X, HasColimit (CostructuredArrow.proj (F.map (c.π.app i).op.toLoc).toFunctor.op
      (op X) ⋙ P)] :
    (F.stageWeightedPresheafCocone D (i := i) c P).pt ≅
      (F.map (c.π.app i).op.toLoc).toFunctor.op ⋙ E.right :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (E.weightedPresheafIso hE)

/-- The stage comparison sends a weighted generator to its Kan unit followed
by the map of the corresponding base-changed morphism. -/
@[reassoc (attr := simp)]
theorem ι_stageWeightedPresheafObjIso_hom_app
    (P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A) (a : (Over i)ᵒᵖ)
    {E : Functor.LeftExtension (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op P}
    (hE : E.IsPointwiseLeftKanExtension)
    [∀ X, HasColimit (CostructuredArrow.proj (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op
      (op X) ⋙ P)] (M : F.obj (.mk (op (D.obj i))))
    (x : (((F.stageHomInSource D).flip.obj a).obj (op M)).Elementsᵒᵖ) :
    dsimp% only [Functor.flip_obj_obj, Functor.comp_obj, flipFunctor_obj,
      Functor.whiskeringLeft_obj_obj, Functor.op_obj, Over.post_obj, Functor.Elements.π_obj]
      (colimit.ι ((π (((F.stageHomInSource D).flip.obj a).obj (op M))).op ⋙ P) x ≫
        (F.stageWeightedPresheafObjIso D P a hE).hom.app (op M) =
      E.hom.app (op x.unop.obj) ≫ E.right.map
        ((((F.stageHomInSourceObjIso D a).hom.app (op M)).app x.unop.obj) x.unop.val).op) := by
  unfold stageWeightedPresheafObjIso
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp]
  let w := (F.stageHomInSourceObjIso D a).hom.app (op M)
  let z := (F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj M
  -- The first map transports the stage weight and the second is the weighted Kan map.
  exact (ι_colimitWithWeight_map_assoc P w x ((E.weightedPresheafIso hE).hom.app (op z))).trans
    (E.ι_weightedPresheafIso_hom_app hE z (w.mapElements.op.obj x))

/-- The weight at the vertex is the Hom weight of the cone leg. -/
theorem stageWeightedPresheafCocone_pt_obj (c : Cone D)
    (P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A)
    (M : F.obj (.mk (op (D.obj i)))) :
    (F.stageWeightedPresheafCocone D (i := i) c P).pt.obj (op M) =
      colimit ((π (F.coneHomWeight D M c)).op ⋙ P) := by
  unfold stageWeightedPresheafCocone stageHomInSourceCocone
  rfl

/-- The limit comparison sends a generator to its canonical structure map in
the left Kan extension. -/
@[reassoc (attr := simp)]
theorem ι_stageWeightedPresheafPointIso_hom_app (c : Cone D)
    (P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A)
    {E : Functor.LeftExtension (F.map (c.π.app i).op.toLoc).toFunctor.op P}
    (hE : E.IsPointwiseLeftKanExtension)
    [∀ X, HasColimit (CostructuredArrow.proj (F.map (c.π.app i).op.toLoc).toFunctor.op
      (op X) ⋙ P)] (M : F.obj (.mk (op (D.obj i))))
    (x : (F.coneHomWeight D M c).Elementsᵒᵖ) :
    colimit.ι ((π (F.coneHomWeight D M c)).op ⋙ P) x ≫
      eqToHom (F.stageWeightedPresheafCocone_pt_obj D c P M).symm ≫
      (F.stageWeightedPresheafPointIso D c P hE).hom.app (op M) =
    E.hom.app (op x.unop.obj) ≫ E.right.map x.unop.val.op := by
  unfold stageWeightedPresheafPointIso
  -- At the explicit weight of the cone point, its vertex transport is an identity.
  erw [eqToHom_refl, Category.id_comp]
  erw [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp]
  exact E.ι_weightedPresheafIso_hom_app hE _ x

end Natural

/-- The presheaf colimit diagram on the stages over `i`. Evaluation at a stage is the
colimit of sections over the stage's Hom weight, as for a pointwise left Kan extension. -/
noncomputable abbrev stagePresheafPullbackDiagram (c : Cone D)
    (P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A) : (Over i)ᵒᵖ ⥤ A :=
  fiberwiseColimit (oppositeGrothendieckComparison (F.stageHomCocone D U c) ⋙
    (π (F.coneHomWeight D U c)).op ⋙ P)

/-- At one stage the presheaf diagram evaluates to the pointwise left Kan extension
along that stage's base-change functor. -/
noncomputable def stagePresheafPullbackDiagramObjIso (c : Cone D) (a : (Over i)ᵒᵖ)
    {P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A}
    {E : Functor.LeftExtension (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op P}
    (hE : E.IsPointwiseLeftKanExtensionAt
      (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U)))
    [HasColimitsOfShape (CostructuredArrow (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op
      (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U))) A]
    [HasColimitsOfShape
      ((F.map (D.map a.unop.hom).op.toLoc).toFunctor ⋙
        coyoneda.obj (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U))).Elementsᵒᵖ A] :
    (F.stagePresheafPullbackDiagram D U c P).obj a ≅
      E.right.obj (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U)) := by
  let t := F.stageHomCocone D U c
  let W := (F.map (D.map a.unop.hom).op.toLoc).toFunctor ⋙
    coyoneda.obj (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U))
  let e : ((F.stageHomDiagram D U).obj a).Elementsᵒᵖ ≌ W.Elementsᵒᵖ :=
    Cat.equivOfIso ((Functor.elementsFunctor ⋙ Cat.opFunctor).mapIso
      (F.stageHomDiagramObjIso D U a))
  let H : W.Elementsᵒᵖ ⥤ A := (π W).op ⋙ P
  have : HasColimitsOfShape W.Elementsᵒᵖ A := by
    dsimp only [W]
    infer_instance
  let fiberIso := oppositeGrothendieckStageDiagramIso t a (F.stageHomDiagramObjIso D U a) P
  exact HasColimit.isoOfNatIso fiberIso ≪≫ Functor.Final.colimitIso e.functor H ≪≫
    hE.isoColimitHomElements.symm

/-- At a later stage, each weighted generator gives the canonical pointwise
Kan extension map indexed by that stage morphism. -/
@[reassoc (attr := simp)]
theorem ι_stagePresheafPullbackDiagramObjIso_hom (c : Cone D) (a : (Over i)ᵒᵖ)
    {P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A}
    {E : Functor.LeftExtension (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op P}
    (hE : E.IsPointwiseLeftKanExtensionAt
      (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U)))
    [HasColimitsOfShape (CostructuredArrow (F.map (D.map a.unop.hom).op.toLoc).toFunctor.op
      (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U))) A]
    [HasColimitsOfShape
      ((F.map (D.map a.unop.hom).op.toLoc).toFunctor ⋙
        coyoneda.obj (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U))).Elementsᵒᵖ A]
    (d : ((F.stageHomDiagram D U).obj a).Elementsᵒᵖ) :
    colimit.ι (Grothendieck.ι (oppositeDiagram (F.stageHomDiagram D U)) a ⋙
        oppositeGrothendieckComparison (F.stageHomCocone D U c) ⋙
        (π (F.coneHomWeight D U c)).op ⋙ P) d ≫
      (F.stagePresheafPullbackDiagramObjIso D U c a hE).hom =
      E.hom.app (op d.unop.obj) ≫ E.right.map
        (((F.stageHomDiagramObjIso D U a).hom.app d.unop.obj) d.unop.val).op := by
  unfold stagePresheafPullbackDiagramObjIso
  erw [HasColimit.ι_isoOfNatIso_hom_assoc, Functor.Final.ι_colimitIso_hom_assoc,
    hE.ι_isoColimitHomElements_inv]
  erw [oppositeGrothendieckStageDiagramIso_hom_app, Category.id_comp]
  rfl

/-- The colimit of the stage presheaf diagram is the value of the pointwise left Kan
extension at the base change of the chosen object to the cone point. -/
noncomputable def stagePresheafPullbackColimitIso [IsCofilteredOrEmpty I] (c : Cone D)
    {P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A}
    {E : Functor.LeftExtension (F.map (c.π.app i).op.toLoc).toFunctor.op P}
    (hE : E.IsPointwiseLeftKanExtensionAt
      (op ((F.map (c.π.app i).op.toLoc).toFunctor.obj U)))
    (h : ∀ V, IsColimit (((evaluation _ _).obj V).mapCocone (F.stageHomCocone D U c)))
    [HasColimitsOfShape (Over i)ᵒᵖ A]
    [HasColimitsOfShape (F.coneHomWeight D U c).Elementsᵒᵖ A]
    [HasColimitsOfShape (CostructuredArrow (F.map (c.π.app i).op.toLoc).toFunctor.op
      (op ((F.map (c.π.app i).op.toLoc).toFunctor.obj U))) A] :
    colimit (F.stagePresheafPullbackDiagram D U c P) ≅
      E.right.obj (op ((F.map (c.π.app i).op.toLoc).toFunctor.obj U)) :=
  colimitOppositeGrothendieckComparisonIso h _ ≪≫ hE.isoColimitHomElements.symm

/-- The limit comparison takes the generator indexed by a stage morphism to the
Kan extension structure map indexed by its image at the limit. -/
@[reassoc (attr := simp)]
theorem ι_stagePresheafPullbackColimitIso_hom [IsCofilteredOrEmpty I] (c : Cone D)
    {P : (F.obj (.mk (op (D.obj i))))ᵒᵖ ⥤ A}
    {E : Functor.LeftExtension (F.map (c.π.app i).op.toLoc).toFunctor.op P}
    (hE : E.IsPointwiseLeftKanExtensionAt
      (op ((F.map (c.π.app i).op.toLoc).toFunctor.obj U)))
    (h : ∀ V, IsColimit (((evaluation _ _).obj V).mapCocone (F.stageHomCocone D U c)))
    [HasColimitsOfShape (Over i)ᵒᵖ A]
    [HasColimitsOfShape (F.coneHomWeight D U c).Elementsᵒᵖ A]
    [HasColimitsOfShape (CostructuredArrow (F.map (c.π.app i).op.toLoc).toFunctor.op
      (op ((F.map (c.π.app i).op.toLoc).toFunctor.obj U))) A]
    (a : (Over i)ᵒᵖ) (d : ((F.stageHomDiagram D U).obj a).Elementsᵒᵖ) :
    colimit.ι (Grothendieck.ι (oppositeDiagram (F.stageHomDiagram D U)) a ⋙
        oppositeGrothendieckComparison (F.stageHomCocone D U c) ⋙
        (π (F.coneHomWeight D U c)).op ⋙ P) d ≫
      colimit.ι (F.stagePresheafPullbackDiagram D U c P) a ≫
      (F.stagePresheafPullbackColimitIso D U c hE h).hom =
      E.hom.app (op d.unop.obj) ≫ E.right.map
        (((F.stageHomComparison D U c).app a).app d.unop.obj d.unop.val).op := by
  let G := (π (F.coneHomWeight D U c)).op ⋙ P
  let t := F.stageHomCocone D U c
  calc
    _ = (colimit.ι (Grothendieck.ι (oppositeDiagram (F.stageHomDiagram D U)) a ⋙
          oppositeGrothendieckComparison t ⋙ G) d ≫
        colimit.ι (F.stagePresheafPullbackDiagram D U c P) a ≫
        (colimitOppositeGrothendieckComparisonIso h G).hom) ≫
          hE.isoColimitHomElements.inv := by
      simp only [stagePresheafPullbackColimitIso, Iso.trans_hom, Iso.symm_hom]
      let x := colimit.ι (Grothendieck.ι
        (oppositeDiagram (F.stageHomDiagram D U)) a ⋙ oppositeGrothendieckComparison t ⋙ G) d
      let y := colimit.ι (F.stagePresheafPullbackDiagram D U c P) a
      let z := (colimitOppositeGrothendieckComparisonIso h G).hom
      let w := hE.isoColimitHomElements.inv
      -- Name the two injections and two comparisons before reassociating their composite.
      change x ≫ y ≫ z ≫ w = (x ≫ y ≫ z) ≫ w
      erw [Category.assoc x (y ≫ z) w, Category.assoc y z w]
      rfl
    _ = _ := by
      rw [ι_colimitOppositeGrothendieckComparisonIso_hom h G a d]
      erw [hE.ι_isoColimitHomElements_inv]
      rfl

end KanExtension

end CategoryTheory.Pseudofunctor

noncomputable section

open CategoryTheory.Functor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor

universe v₁ u₁

variable {I C : Type*} [Category I] [Category C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₁, u₁}) (D : I ⥤ Cᵒᵖ) {i : I}

/-- The fixed-stage Hom diagram indexed by arrows emanating from the stage. -/
abbrev sourceRowHomDiagram (V : F.obj (.mk (D.obj i))) :
    Under i ⥤ F.obj (.mk (D.obj i)) ⥤ Type v₁ :=
  (Over.opEquivOpUnder i).symm.rightOp.functor ⋙ F.stageHomDiagram (i := op i) D.leftOp V

/-- The Hom weight on the row acts on its variable by postcomposition. -/
@[simp↓]
theorem sourceRowHomDiagram_obj_map_apply (V : F.obj (.mk (D.obj i))) (a : Under i)
    {W W' : F.obj (.mk (D.obj i))} (f : W ⟶ W')
    (g : ((F.sourceRowHomDiagram D V).obj a).obj W) :
    ((F.sourceRowHomDiagram D V).obj a).map f g =
      g ≫ (F.map (D.map a.hom).toLoc).toFunctor.map f :=
  -- The under/over equivalence reverses the structure map, and postcomposition by D.leftOp
  -- reverses it back to the base-change arrow D.map a.hom.
  F.presheafHomPostcomp_app_apply V f ((Over.post D.leftOp).op.obj
    ((Over.opEquivOpUnder i).symm.rightOp.functor.obj a)) g

/-- The fixed-source Hom transition pulls back along the right side of the square. -/
@[simp↓]
theorem sourceRowHomDiagram_map_app_apply (V : F.obj (.mk (D.obj i))) {a b : Under i}
    (f : a ⟶ b) (W : F.obj (.mk (D.obj i)))
    (g : ((F.sourceRowHomDiagram D V).obj a).obj W) :
    ((F.sourceRowHomDiagram D V).map f).app W g =
      pullHom g (D.map f.right).unop (D.map b.hom).unop (D.map b.hom).unop
        (D.map_under_w_unop f)
        (D.map_under_w_unop f) :=
  -- The reversed comma map has left component f.right.op. Applying D.leftOp therefore
  -- gives the pullback transition D.map f.right.
  F.stageHomDiagram_map_apply D.leftOp V W ((Over.opEquivOpUnder i).symm.rightOp.functor.map f) g

/-- At an arrow leaving the stage, the row's Hom weight is given by base change along it. -/
def sourceRowHomDiagramObjIso (V : F.obj (.mk (D.obj i))) (a : Under i) :
    (F.sourceRowHomDiagram D V).obj a ≅
      (F.map (D.map a.hom).toLoc).toFunctor ⋙
        coyoneda.obj (op ((F.map (D.map a.hom).toLoc).toFunctor.obj V)) :=
  F.stageHomDiagramObjIso (i := op i) D.leftOp V
    ((Over.opEquivOpUnder i).symm.rightOp.functor.obj a)

/-- The row identification sends each morphism to the same morphism in the Hom weight. -/
@[simp]
theorem sourceRowHomDiagramObjIso_hom_app_apply (V : F.obj (.mk (D.obj i))) (a : Under i)
    (W : F.obj (.mk (D.obj i))) (g : ((F.sourceRowHomDiagram D V).obj a).obj W) :
    dsimp% only [Functor.comp_obj, Functor.flip_obj_obj, Functor.op_obj, Over.post_obj,
      Functor.leftOp_obj, Functor.leftOp_map, op_unop, Quiver.Hom.unop_op,
      Equivalence.rightOp_functor_obj, Equivalence.symm_functor, Over.opEquivOpUnder_inverse_obj,
      Over.mk_hom, Over.mk_left, yoneda_obj_obj]
      (((F.sourceRowHomDiagramObjIso D V a).hom.app W) g = g) :=
  (rfl)

/-- The inverse row identification keeps the underlying morphism. -/
@[simp]
theorem sourceRowHomDiagramObjIso_inv_app_apply (V : F.obj (.mk (D.obj i))) (a : Under i)
    (W : F.obj (.mk (D.obj i))) (g : ((F.sourceRowHomDiagram D V).obj a).obj W) :
    dsimp% only [Functor.comp_obj, Functor.flip_obj_obj, Functor.op_obj, Over.post_obj,
      Functor.leftOp_obj, Functor.leftOp_map, op_unop, Quiver.Hom.unop_op,
      Equivalence.rightOp_functor_obj, Equivalence.symm_functor, Over.opEquivOpUnder_inverse_obj,
      Over.mk_hom, Over.mk_left, yoneda_obj_obj]
      (((F.sourceRowHomDiagramObjIso D V a).inv.app W) g = g) :=
  (rfl)

section HomCocone

variable (V : F.obj (.mk (D.obj i))) (c : Cocone D)

/-- The fixed Hom cocone reindexed along the source row. -/
abbrev sourceRowHomCocone : Cocone (F.sourceRowHomDiagram D V) :=
  (F.stageHomCocone (i := op i) D.leftOp V (coneLeftOpOfCocone c)).whisker
    (Over.opEquivOpUnder i).symm.rightOp.functor

/-- The source-row Hom cocone pulls back a stage morphism along the cocone leg. -/
@[simp↓]
theorem sourceRowHomCocone_ι_app_app_apply (a : Under i) (W : F.obj (.mk (D.obj i)))
    (g : ((F.sourceRowHomDiagram D V).obj a).obj W) :
    ((F.sourceRowHomCocone D V c).ι.app a).app W g =
      pullHom g (c.ι.app a.right).unop (c.ι.app i).unop (c.ι.app i).unop
        (congrArg Quiver.Hom.unop (c.w a.hom)) (congrArg Quiver.Hom.unop (c.w a.hom)) :=
  F.stageHomComparison_app_apply (i := op i) D.leftOp V (coneLeftOpOfCocone c)
    ((Over.opEquivOpUnder i).symm.rightOp.functor.obj a) W g

/-- If the fixed-stage Hom cocone is colimiting at `W`, so is the source-row Hom cocone, by
reindexing along `(Over.opEquivOpUnder i).symm.rightOp`. -/
def isColimitSourceRowHomCoconeAt (W : F.obj (.mk (D.obj i)))
    (h : IsColimit (((evaluation _ _).obj W).mapCocone
      (F.stageHomCocone (i := op i) D.leftOp V (coneLeftOpOfCocone c)))) :
    IsColimit (((evaluation _ _).obj W).mapCocone (F.sourceRowHomCocone D V c)) :=
  (Functor.Final.isColimitWhiskerEquiv (Over.opEquivOpUnder i).symm.rightOp.functor _).symm h

end HomCocone

section WeightedHomCocone

variable {A : Type*} [Category* A]
variable (V : F.obj (.mk (D.obj i))) (c : Cocone D)
variable (P : (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ A)
variable [∀ W : F.obj (.mk (D.obj i)) ⥤ Type v₁, HasColimit ((Elements.π W).op ⋙ P)]

/-- A transition of the weighted source row sends the generator of a stage morphism to the
generator of its pullback along the right side of the square. -/
@[simp↓]
theorem ι_sourceRowHomDiagram_comp_colimitWithWeight_map {a b : Under i} (f : a ⟶ b)
    (x : ((F.sourceRowHomDiagram D V).obj a).Elementsᵒᵖ) :
    colimit.ι ((Elements.π ((F.sourceRowHomDiagram D V).obj a)).op ⋙ P) x ≫
      (F.sourceRowHomDiagram D V ⋙ Elements.colimitWithWeight P).map f =
    colimit.ι ((Elements.π ((F.sourceRowHomDiagram D V).obj b)).op ⋙ P)
      (op (Functor.elementsMk _ x.unop.obj (pullHom x.unop.val (D.map f.right).unop
        (D.map b.hom).unop (D.map b.hom).unop (D.map_under_w_unop f)
        (D.map_under_w_unop f)))) := by
  rw [Functor.comp_map, Elements.ι_colimitWithWeight_map]
  -- The image element is the pullback of `sourceRowHomDiagram_map_app_apply`, which holds
  -- by unfolding the stage Hom transition.
  rfl

/-- Reassociated form of `ι_sourceRowHomDiagram_comp_colimitWithWeight_map`, stated with the
row expressions so that `simp` can rewrite it before unfolding the weighted map. -/
@[simp↓]
theorem ι_sourceRowHomDiagram_comp_colimitWithWeight_map_assoc {a b : Under i} (f : a ⟶ b)
    (x : ((F.sourceRowHomDiagram D V).obj a).Elementsᵒᵖ) {Z : A}
    (h : (F.sourceRowHomDiagram D V ⋙ Elements.colimitWithWeight P).obj b ⟶ Z) :
    colimit.ι ((Elements.π ((F.sourceRowHomDiagram D V).obj a)).op ⋙ P) x ≫
      (F.sourceRowHomDiagram D V ⋙ Elements.colimitWithWeight P).map f ≫ h =
    colimit.ι ((Elements.π ((F.sourceRowHomDiagram D V).obj b)).op ⋙ P)
      (op (Functor.elementsMk _ x.unop.obj (pullHom x.unop.val (D.map f.right).unop
        (D.map b.hom).unop (D.map b.hom).unop (D.map_under_w_unop f)
        (D.map_under_w_unop f)))) ≫ h := by
  rw [← Category.assoc, ι_sourceRowHomDiagram_comp_colimitWithWeight_map]

/-- The source-row Hom cocone yields a cocone of weighted colimits on the source row. -/
abbrev sourceRowWeightedHomCocone :
    Cocone (F.sourceRowHomDiagram D V ⋙ Elements.colimitWithWeight P) :=
  (Elements.colimitWithWeight P).mapCocone (F.sourceRowHomCocone D V c)

/-- A pointwise colimiting source-row Hom cocone makes the weighted Hom cocone on the
source row colimiting. -/
def isColimitSourceRowWeightedHomCocone
    (h : ∀ W : F.obj (.mk (D.obj i)), IsColimit (((evaluation _ _).obj W).mapCocone
      (F.sourceRowHomCocone D V c))) :
    IsColimit (F.sourceRowWeightedHomCocone D V c P) :=
  Elements.isColimitMapCoconeColimitWithWeight P _ h

/-- The source-row weighted Hom cocone sends the generator of a stage morphism to the
generator of its pullback along the cocone leg. -/
@[simp↓]
theorem ι_sourceRowWeightedHomCocone_ι_app (a : Under i)
    (x : ((F.sourceRowHomDiagram D V).obj a).Elementsᵒᵖ) :
    colimit.ι ((Elements.π ((F.sourceRowHomDiagram D V).obj a)).op ⋙ P) x ≫
      (F.sourceRowWeightedHomCocone D V c P).ι.app a =
    colimit.ι ((Elements.π (F.coneHomWeight (i := op i) D.leftOp V
      (coneLeftOpOfCocone c))).op ⋙ P)
      (op (Functor.elementsMk _ x.unop.obj (pullHom x.unop.val (c.ι.app a.right).unop
        (c.ι.app i).unop (c.ι.app i).unop (congrArg Quiver.Hom.unop (c.w a.hom))
        (congrArg Quiver.Hom.unop (c.w a.hom))))) := by
  rw [Functor.mapCocone_ι_app, Elements.ι_colimitWithWeight_map]
  -- The image element is the pullback of `sourceRowHomCocone_ι_app_app_apply`, which holds
  -- by unfolding the stage Hom comparison.
  rfl

/-- Reassociated form of `ι_sourceRowWeightedHomCocone_ι_app`, stated with the row
expressions so that `simp` can rewrite it before unfolding the weighted map. -/
@[simp↓]
theorem ι_sourceRowWeightedHomCocone_ι_app_assoc (a : Under i)
    (x : ((F.sourceRowHomDiagram D V).obj a).Elementsᵒᵖ) {Z : A}
    (h : (F.sourceRowWeightedHomCocone D V c P).pt ⟶ Z) :
    colimit.ι ((Elements.π ((F.sourceRowHomDiagram D V).obj a)).op ⋙ P) x ≫
      (F.sourceRowWeightedHomCocone D V c P).ι.app a ≫ h =
    colimit.ι ((Elements.π (F.coneHomWeight (i := op i) D.leftOp V
      (coneLeftOpOfCocone c))).op ⋙ P)
      (op (Functor.elementsMk _ x.unop.obj (pullHom x.unop.val (c.ι.app a.right).unop
        (c.ι.app i).unop (c.ι.app i).unop (congrArg Quiver.Hom.unop (c.w a.hom))
        (congrArg Quiver.Hom.unop (c.w a.hom))))) ≫ h := by
  rw [← Category.assoc, ι_sourceRowWeightedHomCocone_ι_app]

end WeightedHomCocone

end CategoryTheory.Pseudofunctor

end
