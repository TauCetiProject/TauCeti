/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.UnitaryDual
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric

/-!
# Unitary dual functors on symmetric monoidal categories

A symmetric rigid dagger category with a unitary dual functor has two pivotal structures: the one
induced by the unitary dual functor, which pairs `Xᘁ` with `X` through the daggers of the chosen
evaluation and coevaluation, and the one given by the Drinfeld isomorphisms, which pairs them
through the braiding. They agree exactly when the dagger of every chosen coevaluation is the braided
evaluation, `(η_ X Xᘁ)† = β ≫ ε_ X Xᘁ`. When the braiding is unitary, this is the condition of
Selinger which defines *dagger compact closed categories*.

## Main results

* `TauCeti.daggerPivotalIsoApp_eq_drinfeldIso_iff`: the comparison for one object of a braided
  category.
* `TauCeti.dagger_evaluation_eq_braiding_iff`: for one exact pairing, the condition on the dagger of
  the coevaluation is equivalent to one on the dagger of the evaluation.
* `TauCeti.pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory_iff`: the comparison of the two
  pivotal structures.

## References

* P. Selinger, *Dagger compact closed categories and completely positive maps*, Electron. Notes
  Theor. Comput. Sci. **170** (2007), 139–163. The condition is Definition 2.6 in the QPL 2005
  preliminary version.
* D. Penneys, *Unitary dual functors for unitary multitensor categories*, Higher Structures 4
  (2020), 22–56; arXiv:1808.00323, for unitary dual functors and their pivotal structures.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C]

/-- In a braided dagger monoidal category, the canonical isomorphism `X ≅ Xᘁᘁ` given by the daggers
of the chosen pairings is the Drinfeld isomorphism if and only if the dagger of the coevaluation of
`(X, Xᘁ)` is the braiding followed by the evaluation. -/
theorem daggerPivotalIsoApp_eq_drinfeldIso_iff [BraidedCategory C] (X : C) [HasRightDual X]
    [HasRightDual (Xᘁ : C)] :
    daggerPivotalIsoApp X = drinfeldIso X ↔ dagger (η_ X Xᘁ) = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  rw [← daggerPivotalIsoApp_hom_whiskerRight_evaluation, ← drinfeldIso_hom_comp_evaluation]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Iso.ext (rightHom_ext (X := Xᘁ) h)⟩

/-- In a braided dagger monoidal category, let `(X, Y)` be an exact pairing. The dagger of its
evaluation is its coevaluation followed by the inverse braiding if and only if the dagger of its
coevaluation is the braiding followed by its evaluation. Each equation says that the dagger of the
pairing is the pairing of `Y` with `X` given by the braiding. -/
theorem dagger_evaluation_eq_braiding_iff [BraidedCategory C] (X Y : C) [P : ExactPairing X Y] :
    dagger (ε_ X Y) = η_ X Y ≫ (β_ Y X).inv ↔ dagger (η_ X Y) = (β_ X Y).hom ≫ ε_ X Y := by
  rw [← P.dagger_coevaluation, ← P.dagger_evaluation, ← exactPairing_swap_coevaluation,
    ← exactPairing_swap_evaluation]
  exact ⟨fun h ↦ by rw [ext_of_coevaluation_eq _ _ h], fun h ↦ by rw [ext_of_evaluation_eq _ _ h]⟩

/-- In a symmetric rigid dagger category, the pivotal structure induced by a unitary dual functor is
the canonical one, given by the Drinfeld isomorphisms, if and only if the dagger of every chosen
coevaluation is the braiding followed by the evaluation. -/
theorem pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory_iff [SymmetricCategory C]
    [RigidCategory C] [IsUnitaryDualFunctor C] :
    pivotalCategoryOfUnitaryDual C = symmetricPivotalCategory ↔
      ∀ X : C, dagger (η_ X Xᘁ) = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  simp only [← daggerPivotalIsoApp_eq_drinfeldIso_iff]
  have hU (X : C) : (pivotalCategoryOfUnitaryDual C).pivotalIso.hom.app X =
      (daggerPivotalIsoApp X).hom :=
    (@pivotalIso_hom_app C _ _ _ (pivotalCategoryOfUnitaryDual C) X).trans
      (congrArg Iso.hom (pivotalIsoApp_pivotalCategoryOfUnitaryDual X))
  have hS (X : C) : (symmetricPivotalCategory (C := C)).pivotalIso.hom.app X =
      (drinfeldIso X).hom :=
    (pivotalIso_hom_app X).trans (congrArg Iso.hom (pivotalIsoApp_eq_drinfeldIso X))
  refine ⟨fun h X ↦ Iso.ext ?_, fun h ↦ PivotalCategory.ext (Iso.ext (NatTrans.ext ?_))⟩
  · rw [← hU, h, hS]
  · funext X
    rw [hU, h, hS]

end TauCeti
