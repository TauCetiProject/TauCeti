/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory
public import TauCeti.CategoryTheory.DG.Functor.Evaluation

/-!
# Evaluation of DG functors up to homotopy

Evaluation of cochain-complex-valued DG functors descends to homotopy categories.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.DGFunctor

universe v

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

/-- Evaluation at an object on the homotopy category of cochain-complex-valued DG functors. -/
def homotopyEvaluation (X : C) :
    DGHomotopyCategory R (DGFunctor R C (CochainComplex (ModuleCat.{v} R) ℤ)) ⥤
      _root_.HomotopyCategory (ModuleCat.{v} R) (.up ℤ) :=
  (DGFunctor.evaluation R X).mapDGHomotopyCategory ⋙
    (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).inv

instance (X : C) : (homotopyEvaluation R X).Additive := by
  let E := (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).asEquivalence
  let : E.functor.Additive :=
    inferInstanceAs (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).Additive
  exact inferInstanceAs ((DGFunctor.evaluation R X).mapDGHomotopyCategory ⋙ E.inverse).Additive

instance (X : C) : (homotopyEvaluation R X).Linear R := by
  let E := (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).asEquivalence
  let : E.functor.Linear R :=
    inferInstanceAs ((homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).Linear R)
  exact inferInstanceAs (((DGFunctor.evaluation R X).mapDGHomotopyCategory ⋙ E.inverse).Linear R)

/-- The cochain map at an object given by a closed degree-zero DG natural transformation. -/
def evaluationChainMap (X : C)
    {M N : DGFunctor R C (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    M.toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X :=
  (cochainHomLinearEquivDGCycles R _ _).symm <|
    ⟨(DGFunctor.evaluation R X).dgMap 0 f,
      (DGFunctor.evaluation R X).dgMap_mem_dgCycles hf⟩

/-- The cochain of the evaluated chain map is the homogeneous component of the
DG natural transformation. -/
@[simp]
theorem ofHom_evaluationChainMap (X : C)
    {M N : DGFunctor R C (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    CochainComplex.HomComplex.Cochain.ofHom (evaluationChainMap R X f hf) =
      DGFunctor.dgApp R 0 X f := by
  refine (cochainHomLinearEquivDGCycles_apply_coe R _).symm.trans ?_
  exact (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)).trans
    (DGFunctor.evaluation_dgMap R X f)

/-- On a DG functor viewed in the homotopy category, evaluation is its value at the chosen object
viewed as a cochain complex up to homotopy. -/
def evaluationObjIso (X : C)
    (M : DGFunctor R C (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (homotopyEvaluation R X).obj (DGHomotopyCategory.of R M) ≅
      (_root_.HomotopyCategory.quotient _ _).obj (M.toEnrichedFunctor.obj X) :=
  let E := (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).asEquivalence
  (E.unitIso.app ((_root_.HomotopyCategory.quotient _ _).obj
    (M.toEnrichedFunctor.obj X))).symm

/-- Evaluating the class of a closed morphism gives the homotopy class of its component. -/
@[reassoc]
theorem evaluationObjIso_hom_naturality_homOf (X : C)
    {M N : DGFunctor R C (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    (homotopyEvaluation R X).map (DGHomotopyCategory.homOf R f hf) ≫
        (evaluationObjIso R X N).hom =
      (evaluationObjIso R X M).hom ≫
        (_root_.HomotopyCategory.quotient _ _).map (evaluationChainMap R X f hf) := by
  let E := (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).asEquivalence
  let q := _root_.HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)
  have hEq : (DGFunctor.evaluation R X).mapDGHomotopyCategory.map
        (DGHomotopyCategory.homOf R f hf) =
      E.functor.map (q.map (evaluationChainMap R X f hf)) := by
    refine (EnrichedFunctor.mapDGHomotopyCategory_map_homOf _ _ _).trans ?_
    refine Eq.trans ?_ (homotopyCategoryToDGHomotopyCategory_map_quotient_map
      R (evaluationChainMap R X f hf)).symm
    apply DGHomotopyCategory.homOf_congr
    exact (DGFunctor.evaluation_dgMap R X f).trans
      ((ofHom_evaluationChainMap R X f hf).symm.trans
        (cochainHomLinearEquivDGCycles_apply_coe R _).symm)
  calc
    _ = E.inverse.map (E.functor.map (q.map (evaluationChainMap R X f hf))) ≫
        E.unitIso.inv.app (q.obj (N.toEnrichedFunctor.obj X)) :=
      congrArg (fun k ↦ E.inverse.map k ≫ (evaluationObjIso R X N).hom) hEq
    _ = _ := E.unitIso.inv.naturality (q.map (evaluationChainMap R X f hf))

end TauCeti.DGFunctor
