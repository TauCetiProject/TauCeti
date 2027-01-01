/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Functor.CycleChainMap
public import TauCeti.CategoryTheory.DG.Functor.Evaluation

/-!
# Evaluation of DG functors up to homotopy

Evaluation of cochain-complex-valued DG functors descends to homotopy categories.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.DGFunctor

universe v u

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]

/-- Evaluation at an object on the homotopy category of cochain-complex-valued DG functors. -/
def homotopyEvaluation (X : C) :
    DGHomotopyCategory R (DGFunctor R C (CochainComplex A ℤ)) ⥤
      _root_.HomotopyCategory A (.up ℤ) :=
  (DGFunctor.evaluation R X).mapDGHomotopyCategory ⋙
    (homotopyCategoryToDGHomotopyCategory R A).inv

instance (X : C) : (homotopyEvaluation (A := A) R X).Additive := by
  let E := (homotopyCategoryToDGHomotopyCategory R A).asEquivalence
  let : E.functor.Additive :=
    inferInstanceAs (homotopyCategoryToDGHomotopyCategory R A).Additive
  exact inferInstanceAs ((DGFunctor.evaluation R X).mapDGHomotopyCategory ⋙ E.inverse).Additive

instance (X : C) : (homotopyEvaluation (A := A) R X).Linear R := by
  let E := (homotopyCategoryToDGHomotopyCategory R A).asEquivalence
  let : E.functor.Linear R :=
    inferInstanceAs ((homotopyCategoryToDGHomotopyCategory R A).Linear R)
  exact inferInstanceAs (((DGFunctor.evaluation R X).mapDGHomotopyCategory ⋙ E.inverse).Linear R)

/-- The cochain map at an object given by a closed degree-zero DG natural transformation. -/
def evaluationChainMap (X : C)
    {M N : DGFunctor R C (CochainComplex A ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    M.toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X :=
  (DGFunctor.evaluation R X).cycleChainMap ⟨f, hf⟩

/-- The cochain of the evaluated chain map is the homogeneous component of the
DG natural transformation. -/
@[simp]
theorem ofHom_evaluationChainMap (X : C)
    {M N : DGFunctor R C (CochainComplex A ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    CochainComplex.HomComplex.Cochain.ofHom (evaluationChainMap R X f hf) =
      DGFunctor.dgApp R 0 X f :=
  ((DGFunctor.evaluation R X).ofHom_cycleChainMap ⟨f, hf⟩).trans
    (DGFunctor.evaluation_dgMap R X f)

open CochainComplex.HomComplex in
/-- The component of the evaluated chain map is the diagonal component of the evaluated cochain. -/
@[simp]
theorem evaluationChainMap_f (X : C)
    {M N : DGFunctor R C (CochainComplex A ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) (n : ℤ) :
    (evaluationChainMap R X f hf).f n =
      (dgApp R 0 X f : Cochain _ _ 0).v n n (add_zero n) := by
  rw [← ofHom_evaluationChainMap R X f hf, Cochain.ofHom_v]

/-- Evaluating a DG identity gives the identity chain map. -/
@[simp↓]
theorem evaluationChainMap_id (X : C) (M : DGFunctor R C (CochainComplex A ℤ)) :
    evaluationChainMap R X (dgId R M) ((mem_dgCycles R).mpr (dgDifferential_dgId R M)) =
      𝟙 (M.toEnrichedFunctor.obj X) :=
  (DGFunctor.evaluation R X).cycleChainMap_id M

/-- Evaluation of closed degree-zero transformations preserves composition of chain maps. -/
@[simp]
theorem evaluationChainMap_comp (X : C)
    {M N P : DGFunctor R C (CochainComplex A ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N)
    (g : DGHom R 0 N P) (hg : g ∈ dgCycles R N P) :
    evaluationChainMap R X (dgCompZero R f g) (dgCompZero_mem_dgCycles R hf hg) =
      evaluationChainMap R X f hf ≫ evaluationChainMap R X g hg :=
  (DGFunctor.evaluation R X).cycleChainMap_comp f g hf hg

/-- Evaluating the zero DG transformation gives the zero chain map. -/
@[simp]
theorem evaluationChainMap_zero (X : C) (M N : DGFunctor R C (CochainComplex A ℤ)) :
    evaluationChainMap R X (0 : DGHom R 0 M N) (dgCycles R M N).zero_mem = 0 :=
  (DGFunctor.evaluation R X).cycleChainMap_zero (X := M) (Y := N)

/-- Evaluation of closed degree-zero DG transformations preserves addition. -/
@[simp]
theorem evaluationChainMap_add (X : C) {M N : DGFunctor R C (CochainComplex A ℤ)}
    (f g : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) (hg : g ∈ dgCycles R M N) :
    evaluationChainMap R X (f + g) ((dgCycles R M N).add_mem hf hg) =
      evaluationChainMap R X f hf + evaluationChainMap R X g hg :=
  (DGFunctor.evaluation R X).cycleChainMap_add ⟨f, hf⟩ ⟨g, hg⟩

/-- Evaluation of closed degree-zero DG transformations preserves scalar multiplication. -/
@[simp]
theorem evaluationChainMap_smul (X : C) {M N : DGFunctor R C (CochainComplex A ℤ)}
    (r : R) (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    evaluationChainMap R X (r • f) ((dgCycles R M N).smul_mem r hf) =
      r • evaluationChainMap R X f hf :=
  (DGFunctor.evaluation R X).cycleChainMap_smul r ⟨f, hf⟩

/-- On a DG functor viewed in the homotopy category, evaluation is its value at the chosen object
viewed as a cochain complex up to homotopy. -/
def homotopyEvaluationObjIso (X : C)
    (M : DGFunctor R C (CochainComplex A ℤ)) :
    (homotopyEvaluation R X).obj (DGHomotopyCategory.of R M) ≅
      (_root_.HomotopyCategory.quotient _ _).obj (M.toEnrichedFunctor.obj X) :=
  let E := (homotopyCategoryToDGHomotopyCategory R A).asEquivalence
  (E.unitIso.app ((_root_.HomotopyCategory.quotient _ _).obj
    (M.toEnrichedFunctor.obj X))).symm

/-- Evaluating the class of a closed morphism gives the homotopy class of its component. -/
@[reassoc (attr := simp)]
theorem homotopyEvaluationObjIso_hom_naturality_homOf (X : C)
    {M N : DGFunctor R C (CochainComplex A ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    (homotopyEvaluation R X).map (DGHomotopyCategory.homOf R f hf) ≫
        (homotopyEvaluationObjIso R X N).hom =
      (homotopyEvaluationObjIso R X M).hom ≫
        (_root_.HomotopyCategory.quotient _ _).map (evaluationChainMap R X f hf) := by
  let E := (homotopyCategoryToDGHomotopyCategory R A).asEquivalence
  let q := _root_.HomotopyCategory.quotient A (.up ℤ)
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
  simp only [homotopyEvaluation, Functor.comp_map, homotopyEvaluationObjIso, Iso.symm_hom,
    Iso.app_inv]
  rw [hEq]
  exact E.unitIso.inv.naturality (q.map (evaluationChainMap R X f hf))

end TauCeti.DGFunctor
