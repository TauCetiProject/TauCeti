/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.StageHom
public import Mathlib.CategoryTheory.Limits.Opposites

import Mathlib.CategoryTheory.Filtered.Final

/-!
# Weighted Hom colimits over a fixed source row

The arrows leaving a stage form an under-category. Reindexing the canonical
stage Hom cocone along that row, then applying weighted colimit at a fixed
coefficient presheaf, yields a colimiting cocone when Hom descends pointwise.
This is the fixed-stage row of the sections comparison in
[Stacks Project, Lemma 7.18.4](https://stacks.math.columbia.edu/tag/09YN).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor

universe v u

variable {I C : Type*} [Category I] [Category C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}) (D : I ⥤ Cᵒᵖ) {i : I}

/-- Reverse the arrows in a fixed-source row. -/
abbrev underOpOver (i : I) : Under i ⥤ (Over (op i))ᵒᵖ :=
  opOp (Under i) ⋙ (Over.opEquivOpUnder i).inverse.op

/-- The fixed-stage Hom diagram indexed by arrows emanating from the stage. -/
abbrev sourceRowHomDiagram (V : F.obj (.mk (D.obj i))) :
    Under i ⥤ F.obj (.mk (D.obj i)) ⥤ Type v :=
  underOpOver i ⋙ F.stageHomDiagram (i := op i) D.leftOp V

/-- The Hom weight on the row acts on its variable by postcomposition. -/
theorem sourceRowHomDiagram_obj_map_apply (V : F.obj (.mk (D.obj i))) (a : Under i)
    {W W' : F.obj (.mk (D.obj i))} (f : W ⟶ W')
    (g : ((F.sourceRowHomDiagram D V).obj a).obj W) :
    ((F.sourceRowHomDiagram D V).obj a).map f g =
      g ≫ (F.map (D.map a.hom).toLoc).toFunctor.map f :=
  F.presheafHomPostcomp_app_apply V f ((Over.post D.leftOp).op.obj ((underOpOver i).obj a)) g

/-- The fixed-source Hom transition pulls back along the right side of the square. -/
theorem sourceRowHomDiagram_map_app_apply (V : F.obj (.mk (D.obj i))) {a b : Under i}
    (f : a ⟶ b) (W : F.obj (.mk (D.obj i)))
    (g : ((F.sourceRowHomDiagram D V).obj a).obj W) :
    ((F.sourceRowHomDiagram D V).map f).app W g =
      pullHom g (D.map f.right).unop (D.map b.hom).unop (D.map b.hom).unop
        (congrArg Quiver.Hom.unop
          ((D.map_comp a.hom f.right).symm.trans (congrArg D.map (Under.w f))))
        (congrArg Quiver.Hom.unop
          ((D.map_comp a.hom f.right).symm.trans (congrArg D.map (Under.w f)))) :=
  F.stageHomDiagram_map_apply D.leftOp V W ((underOpOver i).map f) g

section WeightedHomCocone

variable {A : Type*} [Category* A]
variable (V : F.obj (.mk (D.obj i))) (c : Cocone D)
variable (P : (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ A)
variable [∀ W : F.obj (.mk (D.obj i)) ⥤ Type v, HasColimit ((Elements.π W).op ⋙ P)]

/-- The fixed Hom cocone yields a cocone of weighted colimits on the source row. -/
abbrev sourceRowWeightedHomCocone :
    Cocone (F.sourceRowHomDiagram D V ⋙ Elements.colimitWithWeight P) :=
  ((Elements.colimitWithWeight P).mapCocone
    (F.stageHomCocone (i := op i) D.leftOp V (coneLeftOpOfCocone c))).whisker (underOpOver i)

/-- Fixed-stage Hom descent makes the weighted Hom cocone on the source row
colimiting. -/
def isColimitSourceRowWeightedHomCocone
    (h : ∀ W : F.obj (.mk (D.obj i)), IsColimit (((evaluation _ _).obj W).mapCocone
      (F.stageHomCocone (i := op i) D.leftOp V (coneLeftOpOfCocone c)))) :
    IsColimit (F.sourceRowWeightedHomCocone D V c P) := by
  let e := underOpOver i
  haveI : e.Final := by
    dsimp [e, underOpOver]
    infer_instance
  exact (Functor.Final.isColimitWhiskerEquiv e _).symm
    (Elements.isColimitMapCoconeColimitWithWeight P _ h)

/-- The source-row weighted Hom cocone maps each generator by the canonical
limit Hom comparison. -/
@[reassoc]
theorem ι_sourceRowWeightedHomCocone (a : Under i)
    (x : ((F.sourceRowHomDiagram D V).obj a).Elementsᵒᵖ) :
    colimit.ι ((Elements.π ((F.sourceRowHomDiagram D V).obj a)).op ⋙ P) x ≫
      (F.sourceRowWeightedHomCocone D V c P).ι.app a =
    colimit.ι ((Elements.π (F.coneHomWeight (i := op i) D.leftOp V
      (coneLeftOpOfCocone c))).op ⋙ P)
      (((F.stageHomComparison (i := op i) D.leftOp V (coneLeftOpOfCocone c)).app
        ((underOpOver i).obj a)).mapElements.op.obj x) := by
  unfold sourceRowWeightedHomCocone
  exact Elements.ι_colimitWithWeight_map _ _ _

end WeightedHomCocone

end CategoryTheory.Pseudofunctor
