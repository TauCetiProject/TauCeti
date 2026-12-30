/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Monic and epic components of units and counits

Precomposing an adjunction with an equivalence preserves monicity of each counit component.
Dually, postcomposing with an equivalence preserves epicity of each unit component.

When monomorphisms in `D` split, the counit of `F ⊣ G` is epic, so `G` is faithful, as soon as every
object of `D` is a subquotient of an object in the image of `F`.
-/

public section

namespace CategoryTheory.Adjunction

/-- If the counit of `adj` is monic at `M`, so is the counit of `e.toAdjunction.comp adj`. -/
@[to_dual epi_comp_unit_app_of_equivalence
  /-- If the unit of `adj` is epic at `M`, so is the unit of `adj.comp e.toAdjunction'`. -/]
theorem mono_comp_counit_app_of_equivalence
    {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {L : B ⥤ D} {R : D ⥤ B} (adj : L ⊣ R) (e : A ≌ B) (M : D)
    [Mono (adj.counit.app M)] : Mono ((e.toAdjunction.comp adj).counit.app M) := by
  rw [comp_counit_app, Equivalence.toAdjunction_counit]
  exact mono_comp (L.mapIso (e.counitIso.app _)).hom _

/-- If every object of `D` is a subquotient of an object in the image of `F`, and monomorphisms in
`D` split, then a right adjoint of `F` is faithful. -/
theorem faithful_rightAdjoint_of_subquotient {C D : Type*} [Category* C] [Category* D]
    [SplitMonoCategory D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (hF : ∀ Y : D, ∃ (X : C) (A : D) (i : A ⟶ F.obj X) (p : A ⟶ Y), Mono i ∧ Epi p) :
    G.Faithful := by
  have (Y : D) : Epi (adj.counit.app Y) := by
    obtain ⟨X, A, i, p, _, _⟩ := hF Y
    have := isSplitMono_of_mono i
    have h : F.map (adj.homEquiv X Y (retraction i ≫ p)) ≫ adj.counit.app Y = retraction i ≫ p := by
      simp [adj.homEquiv_unit]
    have : Epi (F.map (adj.homEquiv X Y (retraction i ≫ p)) ≫ adj.counit.app Y) := by
      rw [h]
      infer_instance
    exact epi_of_epi (F.map (adj.homEquiv X Y (retraction i ≫ p))) _
  exact adj.faithful_R_of_epi_counit_app

end CategoryTheory.Adjunction
