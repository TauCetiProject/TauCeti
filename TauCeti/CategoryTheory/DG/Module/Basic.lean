/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Localization
public import TauCeti.CategoryTheory.DG.Functor.Evaluation.HomotopyCategory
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

/-- Quasi-isomorphisms of right DG modules are quasi-isomorphisms at each object. -/
def quasiIso (C : Type v) [DGCategory R C] :
    MorphismProperty (HomotopyCategory R C) :=
  ⨅ X : C, (_root_.HomotopyCategory.quasiIso _ _).inverseImage
    (DGFunctor.homotopyEvaluation R (op X))

instance (C : Type v) [DGCategory R C] : (quasiIso R C).IsMultiplicative := by
  unfold quasiIso
  infer_instance

instance (C : Type v) [DGCategory R C] : (quasiIso R C).RespectsIso := by
  unfold quasiIso
  infer_instance

/-- Membership in the localization class is tested by evaluation at every object. -/
theorem mem_quasiIso_iff {M N : HomotopyCategory R C} (f : M ⟶ N) :
    quasiIso R C f ↔ ∀ X : C,
      _root_.HomotopyCategory.quasiIso _ _ ((DGFunctor.homotopyEvaluation R (op X)).map f) := by
  simp only [quasiIso, MorphismProperty.iInf_iff, MorphismProperty.inverseImage_iff]

/-- A closed module map is a quasi-isomorphism precisely when its evaluated cochain maps
are quasi-isomorphisms. -/
theorem homOf_mem_quasiIso_iff
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    quasiIso R C (DGHomotopyCategory.homOf R f hf) ↔
      ∀ X : C, QuasiIso (DGFunctor.evaluationChainMap R (op X) f hf) := by
  rw [mem_quasiIso_iff]
  apply forall_congr'
  intro X
  let W := _root_.HomotopyCategory.quasiIso (ModuleCat.{v} R) (.up ℤ)
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← _root_.HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact W.arrow_mk_iso_iff (Arrow.isoMk
    (DGFunctor.homotopyEvaluationObjIso R (op X) M) (DGFunctor.homotopyEvaluationObjIso R (op X) N)
    (DGFunctor.homotopyEvaluationObjIso_hom_naturality_homOf R (op X) f hf).symm)

end TauCeti.DGModule
