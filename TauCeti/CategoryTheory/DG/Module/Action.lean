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

universe v

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C] {X Y : C}
  (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))

/-- Precomposing a homogeneous map from a representable by the Yoneda image of an arrow
acts on its value by the right module structure, in Mathlib's enriched composition order. -/
theorem dgRepresentableHomEquiv_dgComp_dgPostcompHom {p n q : ℤ} (f : DGHom R p X Y)
    (g : DGHom R n (⟨dgRepresentable R Y⟩ :
      DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) M) (h : p + n = q) :
    dgRepresentableHomEquiv R X M.toEnrichedFunctor q
        (dgComp R (dgPostcompHom R X Y p f) g h) =
      ((M.toEnrichedFunctor.dgMap p (X := op Y) (Y := op X) f :
        Cochain _ _ p).v n q ((add_comm n p).trans h)).hom
          (dgRepresentableHomEquiv R Y M.toEnrichedFunctor n g) := by
  rw [dgRepresentableHomEquiv_apply, DGFunctor.dgApp_dgComp, dgComp_linearHomComplex,
    Cochain.units_smul_v, Cochain.comp_v _ _ h 0 p q (zero_add p) h,
    dgApp_dgPostcompHom]
  -- Evaluation at the identity identifies the representable component with the Hom module.
  erw [ModuleCat.hom_smul, ModuleCat.hom_comp, LinearMap.smul_apply, LinearMap.comp_apply,
    dgPostcomp_v R X f, zero_mul, Int.negOnePow_zero, one_smul, dgId_dgComp]
  erw [← (dgRepresentableHomEquiv R Y M.toEnrichedFunctor n).symm_apply_apply g,
    dgApp_dgRepresentableHomEquiv_symm_v, LinearEquiv.apply_symm_apply, smul_smul,
    Int.units_mul_self, one_smul]

namespace DGModule

/-- A closed degree-zero arrow acts contravariantly by a chain map on a right module. -/
def actionChainMap (f : dgCycles R X Y) :
    M.toEnrichedFunctor.obj (op Y) ⟶ M.toEnrichedFunctor.obj (op X) :=
  (cochainHomLinearEquivDGCycles R _ _).symm
    ⟨_, M.toEnrichedFunctor.dgMap_mem_dgCycles (opDGCycle f).property⟩

/-- The components of the action are those of the cochain assigned to the opposite arrow. -/
@[simp]
theorem actionChainMap_f (f : dgCycles R X Y) (n : ℤ) :
    (actionChainMap R M f).f n =
      (M.toEnrichedFunctor.dgMap 0 (X := op Y) (Y := op X) f.val :
        Cochain _ _ 0).v n n (add_zero n) := by
  simp only [actionChainMap, cochainHomLinearEquivDGCycles_symm_apply_f, opDGCycle_val]

/-- A closed module map commutes with the right action of a closed arrow. -/
@[reassoc]
theorem actionChainMap_naturality (f : dgCycles R X Y)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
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
  have he := congrArg M.toEnrichedFunctor.mapDGHomotopyCategory.map hop
  rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf] at he
  rw [← homOf_cochainHomLinearEquivDGCycles_eq_iff R]
  simpa only [actionChainMap, LinearEquiv.apply_symm_apply] using! he

/-- The identity acts by the identity chain map. -/
@[simp]
theorem actionChainMap_id (X : C) :
    actionChainMap R M ⟨dgId R X, (mem_dgCycles R).2 (dgDifferential_dgId R X)⟩ = 𝟙 _ := by
  ext n : 1
  simp only [actionChainMap_f]
  rw [← dgId_op, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex, Cochain.ofHom_v,
    HomologicalComplex.id_f]

/-- The action reverses the order of composable closed arrows. -/
@[simp]
theorem actionChainMap_comp {Z : C} (f : DGHom R 0 X Y) (g : DGHom R 0 Y Z)
    (hf : f ∈ dgCycles R X Y) (hg : g ∈ dgCycles R Y Z) :
    actionChainMap R M ⟨dgCompZero R f g,
      dgCompZero_mem_dgCycles R hf hg⟩ =
      actionChainMap R M ⟨g, hg⟩ ≫ actionChainMap R M ⟨f, hf⟩ := by
  have h := M.toEnrichedFunctor.dgMap_dgComp (opDGCycle ⟨g, hg⟩).val
    (opDGCycle ⟨f, hf⟩).val (add_zero 0)
  simp only [opDGCycle_val, dgComp_op, zero_mul, Int.negOnePow_zero, one_smul,
    dgComp_degree_zero_right] at h
  ext n : 1
  simp only [HomologicalComplex.comp_f, actionChainMap_f, dgCompZero_def]
  simpa only [Cochain.comp_v _ _ (add_zero 0) n n n (add_zero n) (add_zero n)] using
    congrArg (fun z : Cochain _ _ 0 ↦ z.v n n (add_zero n)) h

end DGModule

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
  erw [dgRepresentableHomIso_hom_f_apply, dgRepresentableHomIso_hom_f_apply]
  exact dgRepresentableHomEquiv_dgComp_dgPostcompHom R M f g (zero_add n)

end TauCeti
