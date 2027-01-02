/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Yoneda
public import TauCeti.CategoryTheory.DG.Opposite.Cycles

/-!
# The right action under DG Yoneda

For a right module M the Yoneda isomorphisms identify precomposition on maps out of
representables with the action of M on the opposite DG category. The Koszul signs of enriched
composition and of the inverse Yoneda map cancel, even for nonclosed homogeneous arrows.

## References

* B. Keller, *Deriving DG categories*, Sections 1–2.
-/

public section

noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex

namespace TauCeti

universe v u w

variable (R : Type v) [CommRing R]
  {C : Type w} [DGCategory R C] {X Y : C}

namespace DGModule

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  (M : DGFunctor R Cᵒᵖ (CochainComplex A ℤ))

/-- A closed degree-zero arrow acts contravariantly by a chain map on a right module. -/
def actionChainMap (f : dgCycles R X Y) :
    M.toEnrichedFunctor.obj (op Y) ⟶ M.toEnrichedFunctor.obj (op X) :=
  M.toEnrichedFunctor.cycleChainMap (opDGCycle f)

/-- The right action is the chain map assigned to the opposite cycle. -/
theorem actionChainMap_def (f : dgCycles R X Y) :
    actionChainMap R M f = M.toEnrichedFunctor.cycleChainMap (opDGCycle f) := (rfl)

/-- The zero arrow acts by the zero chain map. -/
@[simp]
theorem actionChainMap_zero : actionChainMap R M (0 : dgCycles R X Y) = 0 := by
  simp only [actionChainMap, opDGCycle_zero, EnrichedFunctor.cycleChainMap_zero]

/-- The chain action preserves addition of cycles. -/
@[simp]
theorem actionChainMap_add (f g : dgCycles R X Y) :
    actionChainMap R M (f + g) = actionChainMap R M f + actionChainMap R M g := by
  simp only [actionChainMap, opDGCycle_add, EnrichedFunctor.cycleChainMap_add]

/-- The chain action preserves scalar multiples of cycles. -/
@[simp]
theorem actionChainMap_smul (r : R) (f : dgCycles R X Y) :
    actionChainMap R M (r • f) = r • actionChainMap R M f := by
  simp only [actionChainMap, opDGCycle_smul, EnrichedFunctor.cycleChainMap_smul]

/-- The cochain underlying the chain action is the image of the opposite arrow. -/
@[simp]
theorem ofHom_actionChainMap (f : dgCycles R X Y) :
    Cochain.ofHom (actionChainMap R M f) =
      M.toEnrichedFunctor.dgMap 0 (X := op Y) (Y := op X) f.val := by
  simp only [actionChainMap, EnrichedFunctor.ofHom_cycleChainMap, opDGCycle_val]

/-- The components of the action are those of the cochain assigned to the opposite arrow. -/
@[simp]
theorem actionChainMap_f (f : dgCycles R X Y) (n : ℤ) :
    (actionChainMap R M f).f n =
      (M.toEnrichedFunctor.dgMap 0 (X := op Y) (Y := op X) f.val :
        Cochain _ _ 0).v n n (add_zero n) := by
  simp only [actionChainMap, opDGCycle_val, EnrichedFunctor.cycleChainMap_f]

/-- Closed arrows with the same homotopy class act by homotopic chain maps. -/
theorem nonempty_homotopy_actionChainMap {f g : dgCycles R X Y}
    (h : DGHomotopyCategory.homOf R f.val f.property =
      DGHomotopyCategory.homOf R g.val g.property) :
    Nonempty (Homotopy (actionChainMap R M f) (actionChainMap R M g)) := by
  have hop : DGHomotopyCategory.homOf R _ (opDGCycle f).property =
      DGHomotopyCategory.homOf R _ (opDGCycle g).property := by
    rw [DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries] at h ⊢
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [dgDifferential_op, opDGCycle_val, opDGCycle_val, hk]⟩
  exact M.toEnrichedFunctor.nonempty_homotopy_cycleChainMap
    (f := opDGCycle f) (g := opDGCycle g) hop

/-- The identity acts by the identity chain map. -/
@[simp]
theorem actionChainMap_id (X : C) :
    actionChainMap R M ⟨dgId R X, (mem_dgCycles R).2 (dgDifferential_dgId R X)⟩ = 𝟙 _ := by
  refine Eq.trans ?_ (M.toEnrichedFunctor.cycleChainMap_id (op X))
  apply congrArg M.toEnrichedFunctor.cycleChainMap
  exact Subtype.ext ((opDGCycle_val _).trans (dgId_op R X).symm)

/-- The action reverses the order of composable closed arrows. -/
@[simp]
theorem actionChainMap_comp {Z : C} (f : DGHom R 0 X Y) (g : DGHom R 0 Y Z)
    (hf : f ∈ dgCycles R X Y) (hg : g ∈ dgCycles R Y Z) :
    actionChainMap R M ⟨dgCompZero R f g,
      dgCompZero_mem_dgCycles R hf hg⟩ =
      actionChainMap R M ⟨g, hg⟩ ≫ actionChainMap R M ⟨f, hf⟩ := by
  refine Eq.trans ?_ (M.toEnrichedFunctor.cycleChainMap_comp _ _
    (opDGCycle ⟨g, hg⟩).property (opDGCycle ⟨f, hf⟩).property)
  apply congrArg M.toEnrichedFunctor.cycleChainMap
  apply Subtype.ext
  simp only [opDGCycle_val, dgCompZero_def, dgComp_op, zero_mul, Int.negOnePow_zero, one_smul]

variable {C : Type v} [DGCategory R C] {X Y : C}

/-- A closed module map commutes with the right action of a closed arrow. -/
@[reassoc]
theorem actionChainMap_naturality (f : dgCycles R X Y)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex A ℤ)}
    (g : DGHom R 0 M N) (hg : g ∈ dgCycles R M N) :
    actionChainMap R M f ≫ DGFunctor.evaluationChainMap R (op X) g hg =
      DGFunctor.evaluationChainMap R (op Y) g hg ≫ actionChainMap R N f := by
  have h := DGFunctor.dgComp_dgMap_dgApp R g (opDGCycle f).val (add_zero 0) (add_zero 0)
  simp only [zero_mul, Int.negOnePow_zero, one_smul, dgComp_degree_zero_right,
    opDGCycle_val] at h
  ext n : 1
  simp only [HomologicalComplex.comp_f, actionChainMap_f, DGFunctor.evaluationChainMap_f]
  simpa only [Cochain.comp_v _ _ (add_zero 0) n n n (add_zero n) (add_zero n)] using
    congrArg (fun z : Cochain _ _ 0 ↦ z.v n n (add_zero n)) h

end DGModule

variable {C : Type v} [DGCategory R C] {X Y : C}
  (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))

/-- The Yoneda isomorphism intertwines precomposition by a closed arrow on representables
with the contravariant action on the module. -/
@[reassoc]
theorem dgRepresentableHomIso_hom_precomp (f : DGHom R 0 X Y) (hf : f ∈ dgCycles R X Y) :
    dgHomComplexPrecomp (X := (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)))
        (Y := ⟨dgRepresentable R Y⟩)
        ⟨dgPostcompHom R X Y 0 f, dgYoneda_dgMap R f ▸ (dgYoneda R).dgMap_mem_dgCycles hf⟩ M ≫
      (dgRepresentableHomIso R X M.toEnrichedFunctor).hom =
    (dgRepresentableHomIso R Y M.toEnrichedFunctor).hom ≫ DGModule.actionChainMap R M ⟨f, hf⟩ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    dgHomComplexPrecomp_f_apply, DGModule.actionChainMap_f]
  -- The Hom complex uses the DG functor rebuilt from M.toEnrichedFunctor.
  erw [dgRepresentableHomIso_hom_f_apply, dgRepresentableHomIso_hom_f_apply]
  exact dgRepresentableHomEquiv_dgComp_dgPostcompHom R M f g (zero_add n)

end TauCeti
