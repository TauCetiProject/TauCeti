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
  (cochainHomLinearEquivDGCycles R _ _).symm <|
    ⟨(DGFunctor.evaluation R X).dgMap 0 f,
      (DGFunctor.evaluation R X).dgMap_mem_dgCycles hf⟩

/-- The cochain of the evaluated chain map is the homogeneous component of the
DG natural transformation. -/
@[simp]
theorem ofHom_evaluationChainMap (X : C)
    {M N : DGFunctor R C (CochainComplex A ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    CochainComplex.HomComplex.Cochain.ofHom (evaluationChainMap R X f hf) =
      DGFunctor.dgApp R 0 X f := by
  refine (cochainHomLinearEquivDGCycles_apply_coe R _).symm.trans ?_
  exact (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)).trans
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

open CochainComplex.HomComplex in
/-- Evaluating a DG identity gives the identity chain map. -/
@[simp↓]
theorem evaluationChainMap_id (X : C) (M : DGFunctor R C (CochainComplex A ℤ)) :
    evaluationChainMap R X (dgId R M) ((mem_dgCycles R).mpr (dgDifferential_dgId R M)) =
      𝟙 (M.toEnrichedFunctor.obj X) := by
  apply Cochain.ofHom_injective
  rw [ofHom_evaluationChainMap, dgApp_dgId, dgId_linearHomComplex]

open CochainComplex.HomComplex in
/-- Evaluation of closed degree-zero transformations preserves composition of chain maps. -/
@[simp]
theorem evaluationChainMap_comp (X : C)
    {M N P : DGFunctor R C (CochainComplex A ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N)
    (g : DGHom R 0 N P) (hg : g ∈ dgCycles R N P) :
    evaluationChainMap R X (dgCompZero R f g) (dgCompZero_mem_dgCycles R hf hg) =
      evaluationChainMap R X f hf ≫ evaluationChainMap R X g hg := by
  apply Cochain.ofHom_injective
  rw [← dgCompZero_ofHom R]
  simp only [ofHom_evaluationChainMap, dgCompZero_def, dgApp_dgComp]

open CochainComplex.HomComplex in
/-- Evaluating the zero DG transformation gives the zero chain map. -/
@[simp]
theorem evaluationChainMap_zero (X : C) (M N : DGFunctor R C (CochainComplex A ℤ)) :
    evaluationChainMap R X (0 : DGHom R 0 M N) (dgCycles R M N).zero_mem = 0 := by
  apply Cochain.ofHom_injective
  simp only [ofHom_evaluationChainMap, Cochain.ofHom_zero, map_zero]

open CochainComplex.HomComplex in
/-- Evaluation of closed degree-zero DG transformations preserves addition. -/
@[simp]
theorem evaluationChainMap_add (X : C) {M N : DGFunctor R C (CochainComplex A ℤ)}
    (f g : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) (hg : g ∈ dgCycles R M N) :
    evaluationChainMap R X (f + g) ((dgCycles R M N).add_mem hf hg) =
      evaluationChainMap R X f hf + evaluationChainMap R X g hg := by
  apply Cochain.ofHom_injective
  simp only [Cochain.ofHom_add, ofHom_evaluationChainMap, map_add]

open CochainComplex.HomComplex in
/-- Evaluation of closed degree-zero DG transformations preserves scalar multiplication. -/
@[simp]
theorem evaluationChainMap_smul (X : C) {M N : DGFunctor R C (CochainComplex A ℤ)}
    (r : R) (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    evaluationChainMap R X (r • f) ((dgCycles R M N).smul_mem r hf) =
      r • evaluationChainMap R X f hf := by
  apply Cochain.ofHom_injective
  simp only [Cochain.ofHom_smul, ofHom_evaluationChainMap, map_smul]

/-- On a DG functor viewed in the homotopy category, evaluation is its value at the chosen object
viewed as a cochain complex up to homotopy. -/
def evaluationObjIso (X : C)
    (M : DGFunctor R C (CochainComplex A ℤ)) :
    (homotopyEvaluation R X).obj (DGHomotopyCategory.of R M) ≅
      (_root_.HomotopyCategory.quotient _ _).obj (M.toEnrichedFunctor.obj X) :=
  let E := (homotopyCategoryToDGHomotopyCategory R A).asEquivalence
  (E.unitIso.app ((_root_.HomotopyCategory.quotient _ _).obj
    (M.toEnrichedFunctor.obj X))).symm

/-- Evaluating the class of a closed morphism gives the homotopy class of its component. -/
@[reassoc (attr := simp)]
theorem evaluationObjIso_hom_naturality_homOf (X : C)
    {M N : DGFunctor R C (CochainComplex A ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    (homotopyEvaluation R X).map (DGHomotopyCategory.homOf R f hf) ≫
        (evaluationObjIso R X N).hom =
      (evaluationObjIso R X M).hom ≫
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
  calc
    _ = E.inverse.map (E.functor.map (q.map (evaluationChainMap R X f hf))) ≫
        E.unitIso.inv.app (q.obj (N.toEnrichedFunctor.obj X)) :=
      congrArg (fun k ↦ E.inverse.map k ≫ (evaluationObjIso R X N).hom) hEq
    _ = _ := E.unitIso.inv.naturality (q.map (evaluationChainMap R X f hf))

end TauCeti.DGFunctor
