/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Pseudofunctor
public import TauCeti.CategoryTheory.Functor.KanExtension.StageArrow.Limit

/-!
# Evaluating affine étale stage extensions

The arrow-weight computation gives a generator formula for a varying family
of abelian presheaves on affine étale stages. At the chosen limit object,
the pointwise Kan-extension leg is indexed by the base change of the
morphism represented by the original weight element.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {I : Type u} [SmallCategory I] {D : I ⥤ AffineScheme.{u}ᵒᵖ} (c : Cocone D)

local notation "F" => TauCeti.AlgebraicGeometry.Scheme.affineEtalePseudofunctor

variable (U : ∀ i, (D.obj i).unop.obj.AffineEtaleSource)
variable (X : c.pt.unop.obj.AffineEtaleSource)
variable (δ : ∀ i, X ⟶ ((F).stageLimitFunctor c i).obj (U i))

/-- In the affine étale diagram, a generator of the weighted stage colimit goes to the
pointwise extension leg labelled by the corresponding base-changed morphism. -/
theorem ι_affineEtaleStageArrowKanComparison (a : Arrow I)
    (P : (D.obj a.left).unop.obj.AffineEtaleSourceᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    (x : ((F).stageArrowWeight D U a).Elementsᵒᵖ) :
    let E := LeftExtension.mk (pointwiseLeftKanExtension ((F).stageLimitFunctor c a.left).op P)
      (pointwiseLeftKanExtensionUnit ((F).stageLimitFunctor c a.left).op P)
    let hE := (pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
      ((F).stageLimitFunctor c a.left).op P) (op X)
    colimit.ι ((Elements.π ((F).stageArrowWeight D U a)).op ⋙ P) x ≫
      (F).stageArrowKanComparison c U X δ a P E hE =
    E.hom.app (op x.unop.obj) ≫ E.right.map
      (((F).stageArrowLimitWeightComparison c U X δ a).app x.unop.obj x.unop.val).op :=
  (F).ι_stageArrowKanComparison c U X δ a P _ _ x

end AlgebraicGeometry.Scheme
