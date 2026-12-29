/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Localization
public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory
public import TauCeti.CategoryTheory.DG.Functor.Evaluation
public import TauCeti.CategoryTheory.DG.Opposite.Basic

/-!
# Right modules over a DG category

Right modules are DG functors from the opposite DG category to cochain complexes.
Evaluation descends to their homotopy category and detects pointwise quasi-isomorphisms.
-/

public section

noncomputable section

open CategoryTheory Opposite

namespace TauCeti.DGModule

universe v

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

/-- The homotopy category of right DG modules, with degree-zero cohomology of the Hom
complexes as its morphisms. -/
abbrev HomotopyCategory (C : Type v) [DGCategory R C] :=
  DGHomotopyCategory R (DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))

/-- Evaluation at an object on the homotopy category of right DG modules. -/
def evaluation (X : C) :
    HomotopyCategory R C ⥤ _root_.HomotopyCategory (ModuleCat.{v} R) (.up ℤ) :=
  (DGFunctor.evaluation R (op X)).mapDGHomotopyCategory ⋙
    (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).inv

/-- The cochain map at an object given by a closed degree-zero module map. -/
def evaluationChainMap (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    M.toEnrichedFunctor.obj (op X) ⟶ N.toEnrichedFunctor.obj (op X) :=
  (cochainHomLinearEquivDGCycles R _ _).symm <|
    ⟨(DGFunctor.evaluation R (op X)).dgMap 0 f,
      (DGFunctor.evaluation R (op X)).dgMap_mem_dgCycles hf⟩

/-- The cochain of the evaluated chain map is the homogeneous component of the module map. -/
@[simp]
theorem ofHom_evaluationChainMap (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    CochainComplex.HomComplex.Cochain.ofHom (evaluationChainMap R X f hf) =
      DGFunctor.dgApp R 0 (op X) f := by
  refine (cochainHomLinearEquivDGCycles_apply_coe R _).symm.trans ?_
  exact (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)).trans
    (DGFunctor.evaluation_dgMap R (op X) f)

/-- On a module viewed in the homotopy category, evaluation is its value at the chosen object
viewed as a cochain complex up to homotopy. -/
def evaluationObjIso (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (evaluation R X).obj (DGHomotopyCategory.of R M) ≅
      (_root_.HomotopyCategory.quotient _ _).obj (M.toEnrichedFunctor.obj (op X)) :=
  let E := (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).asEquivalence
  (E.unitIso.app ((_root_.HomotopyCategory.quotient _ _).obj
    (M.toEnrichedFunctor.obj (op X)))).symm

/-- Evaluating the class of a closed morphism gives the homotopy class of its component. -/
@[reassoc]
theorem evaluation_map_homOf (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    (evaluation R X).map (DGHomotopyCategory.homOf R f hf) ≫
        (evaluationObjIso R X N).hom =
      (evaluationObjIso R X M).hom ≫
        (_root_.HomotopyCategory.quotient _ _).map (evaluationChainMap R X f hf) := by
  let E := (homotopyCategoryToDGHomotopyCategory R (ModuleCat.{v} R)).asEquivalence
  let q := _root_.HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)
  have hEq : (DGFunctor.evaluation R (op X)).mapDGHomotopyCategory.map
        (DGHomotopyCategory.homOf R f hf) =
      E.functor.map (q.map (evaluationChainMap R X f hf)) := by
    refine (EnrichedFunctor.mapDGHomotopyCategory_map_homOf _ _ _).trans ?_
    refine Eq.trans ?_ (homotopyCategoryToDGHomotopyCategory_map_quotient_map
      R (evaluationChainMap R X f hf)).symm
    apply DGHomotopyCategory.homOf_congr
    exact (DGFunctor.evaluation_dgMap R (op X) f).trans
      ((ofHom_evaluationChainMap R X f hf).symm.trans
        (cochainHomLinearEquivDGCycles_apply_coe R _).symm)
  calc
    _ = E.inverse.map (E.functor.map (q.map (evaluationChainMap R X f hf))) ≫
        E.unitIso.inv.app (q.obj (N.toEnrichedFunctor.obj (op X))) :=
      congrArg (fun k ↦ E.inverse.map k ≫ (evaluationObjIso R X N).hom) hEq
    _ = _ := E.unitIso.inv.naturality (q.map (evaluationChainMap R X f hf))

/-- Quasi-isomorphisms of right DG modules are quasi-isomorphisms at each object. -/
def quasiIsos (C : Type v) [DGCategory R C] :
    MorphismProperty (HomotopyCategory R C) :=
  ⨅ X : C, (_root_.HomotopyCategory.quasiIso _ _).inverseImage (evaluation R X)

instance (C : Type v) [DGCategory R C] : (quasiIsos R C).IsMultiplicative := by
  unfold quasiIsos
  infer_instance

instance (C : Type v) [DGCategory R C] : (quasiIsos R C).RespectsIso := by
  unfold quasiIsos
  infer_instance

/-- Membership in the localization class is tested by evaluation at every object. -/
theorem quasiIsos_iff {M N : HomotopyCategory R C} (f : M ⟶ N) :
    quasiIsos R C f ↔ ∀ X : C, _root_.HomotopyCategory.quasiIso _ _ ((evaluation R X).map f) := by
  simp only [quasiIsos, MorphismProperty.iInf_iff, MorphismProperty.inverseImage_iff]

/-- A closed module map is a quasi-isomorphism precisely when its evaluated cochain maps
are quasi-isomorphisms. -/
theorem quasiIsos_homOf_iff
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    quasiIsos R C (DGHomotopyCategory.homOf R f hf) ↔
      ∀ X : C, QuasiIso (evaluationChainMap R X f hf) := by
  rw [quasiIsos_iff]
  apply forall_congr'
  intro X
  let W := _root_.HomotopyCategory.quasiIso (ModuleCat.{v} R) (.up ℤ)
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← _root_.HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact W.arrow_mk_iso_iff (Arrow.isoMk (evaluationObjIso R X M) (evaluationObjIso R X N)
    (evaluation_map_homOf R X f hf).symm)

end TauCeti.DGModule
