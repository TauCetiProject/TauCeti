/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Elements.CostructuredArrow
public import TauCeti.CategoryTheory.Elements.FilteredColimit
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Limits.Types.Filtered

import Mathlib.CategoryTheory.Filtered.Final

/-!
# Hom weights of an inverse system of fibres

For a pseudofunctor to categories and an object in one stage, base change along a cone
gives a cocone of Hom weights on the slice over that stage. The pointwise colimit criterion
uses descent of morphisms and descent of equality at a common later stage.

* [Stacks Project, Lemma 7.18.3](https://stacks.math.columbia.edu/tag/0A35)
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

/-- At an index over `i`, the corresponding Hom weight is given by base change along that index. -/
def stageHomDiagramObjIso (a : (Over i)ᵒᵖ) :
    (F.stageHomDiagram D U).obj a ≅
      (F.map (D.map a.unop.hom).op.toLoc).toFunctor ⋙
        coyoneda.obj (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {V V'} f ↦ by
    apply ConcreteCategory.hom_ext
    intro g
    exact F.presheafHomPostcomp_app_apply U f ((Over.post (X := i) D).op.obj a) g)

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
  let G := (π (F.coneHomWeight D U c)).op ⋙ P
  let W := (F.map (D.map a.unop.hom).op.toLoc).toFunctor ⋙
    coyoneda.obj (op ((F.map (D.map a.unop.hom).op.toLoc).toFunctor.obj U))
  let e : ((F.stageHomDiagram D U).obj a).Elementsᵒᵖ ≌ W.Elementsᵒᵖ :=
    Cat.equivOfIso ((Functor.elementsFunctor ⋙ Cat.opFunctor).mapIso
      (F.stageHomDiagramObjIso D U a))
  let H : W.Elementsᵒᵖ ⥤ A := (π W).op ⋙ P
  have : HasColimitsOfShape W.Elementsᵒᵖ A := by
    dsimp only [W]
    infer_instance
  let fiberIso : (Grothendieck.ι (oppositeDiagram (F.stageHomDiagram D U)) a ⋙
      oppositeGrothendieckComparison t ⋙ G) ≅ e.functor ⋙ H :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ιCompOppositeGrothendieckComparison t a) G ≪≫
      Iso.refl _
  exact HasColimit.isoOfNatIso fiberIso ≪≫ Functor.Final.colimitIso e.functor H ≪≫
    hE.isoColimitHomElements.symm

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

end KanExtension

end CategoryTheory.Pseudofunctor
