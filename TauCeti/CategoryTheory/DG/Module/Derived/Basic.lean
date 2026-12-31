/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.CategoryTheory.DG.Module.Basic

/-!
# The derived category of right DG modules

The derived category localizes the homotopy category of right DG modules at pointwise
quasi-isomorphisms. Evaluation at an object descends to the derived category of the base ring.
-/

public section

noncomputable section

open CategoryTheory Opposite

namespace TauCeti.DGModule

universe v w

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

/-- The derived category of a small DG category, obtained by inverting the pointwise
quasi-isomorphisms of right DG modules in their homotopy category. -/
abbrev DerivedCategory (C : Type v) [DGCategory R C] : Type (v + 1) :=
  (quasiIso R C).Localization

namespace DerivedCategory

/-- The localization functor from the homotopy category of right DG modules. -/
abbrev Q (C : Type v) [DGCategory R C] : HomotopyCategory R C ⥤ DerivedCategory R C :=
  (quasiIso R C).Q

/-- Every derived module is the localization of the class of an actual DG module. -/
theorem exists_Q_obj_of_eq (M : DerivedCategory R C) :
    ∃ N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ),
      (Q R C).obj (DGHomotopyCategory.of R N) = M := by
  obtain ⟨N, rfl⟩ := (Localization.Construction.objEquiv (quasiIso R C)).surjective M
  obtain ⟨N, rfl⟩ := DGHomotopyCategory.of_surjective R N
  exact ⟨N, (Localization.Construction.objEquiv_apply _ _).symm⟩

section Evaluation

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- Evaluation of a right DG module at an object, with values in the derived category of the
base ring. -/
def evaluation (X : C) :
    DerivedCategory R C ⥤ _root_.DerivedCategory (ModuleCat.{v} R) :=
  Localization.Construction.lift (DGFunctor.homotopyEvaluation R (op X) ⋙ _root_.DerivedCategory.Qh)
    (fun _ _ f hf ↦
      (_root_.DerivedCategory.isIso_Qh_map_iff _).2 ((mem_quasiIso_iff R f).1 hf X))

/-- Derived evaluation on a homotopy class is evaluation followed by localization of
complexes. -/
@[simp]
theorem Q_comp_evaluation (X : C) :
    Q R C ⋙ evaluation R X = DGFunctor.homotopyEvaluation R (op X) ⋙ _root_.DerivedCategory.Qh :=
  Localization.Construction.fac _ _

/-- Derived evaluation of a localized module is the localization of its value. -/
def evaluationObjIso (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (evaluation R X).obj ((Q R C).obj (DGHomotopyCategory.of R M)) ≅
      _root_.DerivedCategory.Q.obj (M.toEnrichedFunctor.obj (op X)) :=
  (eqToIso (Q_comp_evaluation R X)).app _ ≪≫
    _root_.DerivedCategory.Qh.mapIso (DGFunctor.homotopyEvaluationObjIso R (op X) M) ≪≫
    (_root_.DerivedCategory.quotientCompQhIso _).app _

/-- The derived evaluation comparison is induced by the homotopy evaluation comparison. -/
theorem evaluationObjIso_hom (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (evaluationObjIso R X M).hom =
      (eqToIso (Q_comp_evaluation R X)).hom.app (DGHomotopyCategory.of R M) ≫
        _root_.DerivedCategory.Qh.map (DGFunctor.homotopyEvaluationObjIso R (op X) M).hom ≫
          (_root_.DerivedCategory.quotientCompQhIso _).hom.app
            (M.toEnrichedFunctor.obj (op X)) := by
  simp only [evaluationObjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]

/-- Derived evaluation sends the localized class of a closed map to the localized
cochain map at the chosen object. -/
@[reassoc (attr := simp)]
theorem evaluationObjIso_hom_naturality_Q_map_homOf (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    (evaluation R X).map ((Q R C).map (DGHomotopyCategory.homOf R f hf)) ≫
        (evaluationObjIso R X N).hom =
      (evaluationObjIso R X M).hom ≫
        _root_.DerivedCategory.Q.map (DGFunctor.evaluationChainMap R (op X) f hf) := by
  have h := (eqToIso (Q_comp_evaluation R X)).hom.naturality
    (DGHomotopyCategory.homOf R f hf)
  dsimp only [Functor.comp_map] at h
  simp only [evaluationObjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc,
    reassoc_of% h]
  rw [← _root_.DerivedCategory.Qh.map_comp_assoc,
    DGFunctor.homotopyEvaluationObjIso_hom_naturality_homOf, Functor.map_comp, Category.assoc]
  rw [_root_.DerivedCategory.quotientCompQhIso_hom_naturality]

/-- Homology of derived evaluation on a localized module is homology of its value. -/
def evaluationHomologyObjIso (X : C) (n : ℤ)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
        ((evaluation R X).obj ((Q R C).obj (DGHomotopyCategory.of R M))) ≅
      (M.toEnrichedFunctor.obj (op X)).homology n :=
  (_root_.DerivedCategory.homologyFunctor _ n).mapIso (evaluationObjIso R X M) ≪≫
    (_root_.DerivedCategory.homologyFunctorFactors _ n).app _

/-- The homology comparison is obtained by applying homology to the derived evaluation
comparison and using the factorization of the homology functor. -/
theorem evaluationHomologyObjIso_hom (X : C) (n : ℤ)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (evaluationHomologyObjIso R X n M).hom =
      (_root_.DerivedCategory.homologyFunctor _ n).map (evaluationObjIso R X M).hom ≫
        (_root_.DerivedCategory.homologyFunctorFactors _ n).hom.app
          (M.toEnrichedFunctor.obj (op X)) :=
  (rfl)

/-- Homology of derived evaluation acts on a localized closed map by the homology
map of its evaluated component. -/
@[reassoc (attr := simp)]
theorem evaluationHomologyObjIso_hom_naturality_Q_map_homOf (X : C) (n : ℤ)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    (_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map
        ((evaluation R X).map ((Q R C).map (DGHomotopyCategory.homOf R f hf))) ≫
        (evaluationHomologyObjIso R X n N).hom =
      (evaluationHomologyObjIso R X n M).hom ≫
        HomologicalComplex.homologyMap (DGFunctor.evaluationChainMap R (op X) f hf) n := by
  simp only [evaluationHomologyObjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Category.assoc]
  rw [← Functor.map_comp_assoc, evaluationObjIso_hom_naturality_Q_map_homOf,
    Functor.map_comp, Category.assoc, _root_.DerivedCategory.homologyFunctorFactors_hom_naturality]

end Evaluation

/-- Localization inverts exactly the pointwise quasi-isomorphisms of right DG modules. -/
@[simp]
theorem isIso_Q_map_iff_mem_quasiIso {M N : HomotopyCategory R C} (f : M ⟶ N) :
    IsIso ((Q R C).map f) ↔ quasiIso R C f := by
  refine ⟨fun hf ↦ (mem_quasiIso_iff R f).2 fun X ↦ ?_, Localization.inverts _ _ f⟩
  let := HasDerivedCategory.standard (ModuleCat.{v} R)
  apply (_root_.DerivedCategory.isIso_Qh_map_iff _).1
  exact (NatIso.isIso_map_iff (eqToIso (Q_comp_evaluation R X)) f).1
    ((evaluation R X).map_isIso ((Q R C).map f))

end DerivedCategory

end TauCeti.DGModule
