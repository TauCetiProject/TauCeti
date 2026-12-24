/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle

/-!
# Comparison of unit cocycles under pullback

An isomorphism between pullbacks of quasicoherent sheaves compares their pulled-back descent
data with the twist by the cocycle of chart isomorphisms. The comparison gives transition
equations for chart units on the pulled-back intersections.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.Scheme.Modules Descent

variable {Z : Scheme.{u}}

variable {κ : Type*} {S : Scheme.{u}} {Y Y' : κ → Scheme.{u}}
  (d : ∀ a, Y a ⟶ Z) (d' : ∀ a, Y' a ⟶ S) (q : S ⟶ Z) (p' : ∀ a, Y' a ⟶ Y a)
  (w : ∀ a, p' a ≫ d a = d' a ≫ q) (Q₁ Q₂ : QuasicoherentSheaf Z)
  (hinv : ∀ a, SheafOfModules.isInvertible (Y a)
    (((qcohPseudofunctor.toDescentData d).obj Q₂).obj a).obj)
  (α : (pullback q).obj Q₁.obj ≅ (pullback q).obj Q₂.obj)
  (σQ : ∀ a, ((qcohPseudofunctor.toDescentData d).obj Q₁).obj a ≅
    ((qcohPseudofunctor.toDescentData d).obj Q₂).obj a)

/-- Given an isomorphism `α : q^*Q₁ ≅ q^*Q₂` and chart isomorphisms `σQ`, this compares
the pullback along `p'` of the descent datum of `Q₂` with its twist by the pullback of
`UnitCocycle.ofIso D₁ D₂ σQ hinv`, where `D₁` and `D₂` are the descent data for `Q₁` and
`Q₂`. -/
def descentDataComparisonIso :
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
        (f := d) (f' := d') (α := id)
        (p' := p') w).obj
      ((qcohPseudofunctor.toDescentData d).obj Q₂) ≅
      ((UnitCocycle.ofIso
          ((qcohPseudofunctor.toDescentData d).obj Q₁)
          ((qcohPseudofunctor.toDescentData d).obj Q₂)
          σQ hinv).pull
            (f := d) (f' := d') (α := id)
            (p' := p') w).twist
        ((Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
          (f := d) (f' := d') (α := id)
          (p' := p') w).obj
          ((qcohPseudofunctor.toDescentData d).obj Q₂)) :=
  let D₁ := (qcohPseudofunctor.toDescentData d).obj Q₁
  let D₂ := (qcohPseudofunctor.toDescentData d).obj Q₂
  let αQ : (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj Q₁ ≅
      (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj Q₂ := ObjectProperty.isoMk _ α
  ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := d) (f' := d') (α := id) (p' := p') w).app Q₂) ≪≫
    ((qcohPseudofunctor.toDescentData d').mapIso αQ).symm ≪≫
    ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := d) (f' := d') (α := id) (p' := p') w).app Q₁).symm ≪≫
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
      (f := d) (f' := d') (α := id) (p' := p') w).mapIso
      (UnitCocycle.isoTwistOfIso D₁ D₂ σQ hinv) ≪≫
    (UnitCocycle.ofIso D₁ D₂ σQ hinv).pullFunctorObjTwistIso
      (f := d) (f' := d') (α := id) (p' := p') w D₂

/-- Component formula for `descentDataComparisonIso`. -/
@[simp] lemma descentDataComparisonIso_hom_app
    (a : κ) :
    ((descentDataComparisonIso d d' q p' w Q₁ Q₂ hinv α σQ).hom.hom a).hom =
      (pullbackCompIsoOfCommSq (CommSq.mk (w a))).hom.app Q₂.obj ≫
        (pullback (d' a)).map α.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (w a))).inv.app Q₁.obj ≫
        (pullback (p' a)).map (σQ a).hom.hom := by
  have h1 := qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_hom_hom_hom
    d d' q p' w Q₂ a
  have h2 := qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_inv_hom_hom
    d d' q p' w Q₁ a
  have h3 := UnitCocycle.isoTwistOfIso_hom_hom
    ((qcohPseudofunctor.toDescentData d).obj Q₁)
    ((qcohPseudofunctor.toDescentData d).obj Q₂) σQ
    hinv a
  simp only [descentDataComparisonIso, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.DescentData.comp_hom, UnitCocycle.pullFunctorObjTwistIso_hom_hom]
  -- The evaluation formulas use the underlying module objects, while the component
  -- composite is typed in the quasicoherent full subcategory. Plain `rw` cannot
  -- match the terms without unfolding the pseudofunctor's object and Hom types.
  erw [← h1, ← h2, Category.comp_id]
  have he := congrArg (fun k ↦ (pullback (p' a)).map k.hom) h3
  -- The twisted descent datum keeps the same chart objects. Unfolding them lets
  -- this rewrite match the target of the last pullback map.
  erw [← he]
  -- Descent morphisms compose pointwise, and both the inclusion into modules
  -- and descent pullback act on components by their underlying functors.
  rfl

end TauCeti.AlgebraicGeometry
