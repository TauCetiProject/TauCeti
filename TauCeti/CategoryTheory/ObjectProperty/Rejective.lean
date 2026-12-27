/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Opposites
public import TauCeti.CategoryTheory.ObjectProperty.Approximation
import TauCeti.CategoryTheory.Adjunction.EpiMono

/-!
# Rejective full subcategories

A full subcategory is right rejective if its inclusion admits a right adjoint with pointwise
monic counit. A monic right approximation of each object makes factorization through it unique
and thus constructs the right adjoint. Passing to the opposite category gives the criterion for
left rejectivity in terms of epic left approximations.

## References

* M. Tsukamoto, *Strongly quasi-hereditary algebras and rejective subcategories*,
  Nagoya Mathematical Journal 237 (2020), 10–38, Definition 3.11 and Proposition 3.12.
-/

public section

namespace CategoryTheory.ObjectProperty

universe v u

variable {C : Type u} [Category.{v} C]

/-- The full subcategory on `P` is right rejective if the inclusion has a right adjoint with
pointwise monic counit. -/
structure IsRightRejective (P : ObjectProperty C) : Prop where
  /-- A right adjoint whose counit components are monomorphisms in the ambient category. -/
  exists_rightAdjoint : ∃ (r : C ⥤ P.FullSubcategory) (adj : P.ι ⊣ r),
    ∀ M, Mono (adj.counit.app M)

/-- The full subcategory on `P` is left rejective if the inclusion has a left adjoint with
pointwise epic unit. -/
structure IsLeftRejective (P : ObjectProperty C) : Prop where
  /-- A left adjoint whose unit components are epimorphisms in the ambient category. -/
  exists_leftAdjoint : ∃ (l : C ⥤ P.FullSubcategory) (adj : l ⊣ P.ι),
    ∀ M, Epi (adj.unit.app M)

/-- Right rejectivity is equivalent to the existence of monic right approximations. -/
theorem isRightRejective_iff_forall_exists_isRightApproximation_and_mono (P : ObjectProperty C) :
    P.IsRightRejective ↔ ∀ M : C, ∃ (X : C) (f : X ⟶ M), P.IsRightApproximation f ∧ Mono f := by
  constructor
  · intro hP M
    obtain ⟨r, adj, h⟩ := hP.exists_rightAdjoint
    refine ⟨(r.obj M).obj, adj.counit.app M, ?_, h M⟩
    refine IsRightApproximation.mk (r.obj M).property fun Y hY g ↦ ?_
    let Y' : P.FullSubcategory := ⟨Y, hY⟩
    refine ⟨P.ι.map (adj.homEquiv Y' M g), ?_⟩
    simpa only [Adjunction.homEquiv_counit] using (adj.homEquiv Y' M).symm_apply_apply g
  · intro h
    choose X f hf hmono using h
    let R (M : C) : P.FullSubcategory := ⟨X M, (hf M).prop⟩
    let e (Y : P.FullSubcategory) (M : C) : (P.ι.obj Y ⟶ M) ≃ (Y ⟶ R M) :=
      (Equiv.ofBijective (fun g : Y ⟶ R M ↦ g.hom ≫ f M) (by
        have := hmono M
        constructor
        · intro a b hab
          exact hom_ext P ((cancel_mono (f M)).mp hab)
        · intro g
          obtain ⟨k, hk⟩ := (hf M).factors Y.property g
          exact ⟨homMk k, hk⟩)).symm
    have fac (Y : P.FullSubcategory) (M : C) (g : P.ι.obj Y ⟶ M) :
        (e Y M g).hom ≫ f M = g := (e Y M).symm_apply_apply g
    have he (Y' Y : P.FullSubcategory) (M : C) (a : Y' ⟶ Y) (g : P.ι.obj Y ⟶ M) :
        e Y' M (P.ι.map a ≫ g) = a ≫ e Y M g := by
      have := hmono M
      apply hom_ext P
      apply (cancel_mono (f M)).mp
      simp [fac]
    have counit_eq (M : C) : (Adjunction.adjunctionOfEquivRight e he).counit.app M = f M :=
      (Adjunction.adjunctionOfEquivRight_counit_app e he M).trans (Category.id_comp _)
    exact ⟨⟨_, Adjunction.adjunctionOfEquivRight e he, fun M ↦ (counit_eq M).symm ▸ hmono M⟩⟩

/-- The opposite full subcategory is right rejective exactly when the original is left rejective. -/
@[simp]
theorem isRightRejective_op_iff (P : ObjectProperty C) :
    P.op.IsRightRejective ↔ P.IsLeftRejective := by
  constructor
  · intro hP
    obtain ⟨r, adj, h⟩ := hP.exists_rightAdjoint
    let a : P.ι.op ⊣ r ⋙ P.opEquivalence.functor := P.opEquivalence.symm.toAdjunction.comp adj
    refine ⟨⟨_, a.unop, fun M ↦ ?_⟩⟩
    have := h (Opposite.op M)
    exact (unop_epi_iff _).mpr (adj.mono_comp_counit_app_of_equivalence P.opEquivalence.symm _)
  · intro hP
    obtain ⟨l, adj, h⟩ := hP.exists_leftAdjoint
    let a : P.op.ι ⊣ l.op ⋙ P.opEquivalence.inverse := P.opEquivalence.toAdjunction.comp adj.op
    refine ⟨⟨_, a, fun M ↦ ?_⟩⟩
    have : Mono (adj.op.counit.app M) := by simpa using h M.unop
    exact adj.op.mono_comp_counit_app_of_equivalence P.opEquivalence M

/-- The opposite full subcategory is left rejective exactly when the original is right rejective. -/
@[simp]
theorem isLeftRejective_op_iff (P : ObjectProperty C) :
    P.op.IsLeftRejective ↔ P.IsRightRejective := by
  constructor
  · intro hP
    obtain ⟨l, adj, h⟩ := hP.exists_leftAdjoint
    let a : l ⋙ P.opEquivalence.functor ⊣ P.ι.op := adj.comp P.opEquivalence.toAdjunction
    refine ⟨⟨_, a.unop, fun M ↦ ?_⟩⟩
    have := h (Opposite.op M)
    exact (unop_mono_iff _).mpr (adj.epi_comp_unit_app_of_equivalence P.opEquivalence.symm _)
  · intro hP
    obtain ⟨r, adj, h⟩ := hP.exists_rightAdjoint
    let a : r.op ⋙ P.opEquivalence.inverse ⊣ P.op.ι := adj.op.comp P.opEquivalence.symm.toAdjunction
    refine ⟨⟨_, a, fun M ↦ ?_⟩⟩
    have : Epi (adj.op.unit.app M) := by simpa using h M.unop
    exact adj.op.epi_comp_unit_app_of_equivalence P.opEquivalence M

/-- Left rejectivity is equivalent to the existence of epic left approximations. -/
theorem isLeftRejective_iff_forall_exists_isLeftApproximation_and_epi (P : ObjectProperty C) :
    P.IsLeftRejective ↔ ∀ M : C, ∃ (X : C) (f : M ⟶ X), P.IsLeftApproximation f ∧ Epi f := by
  rw [← isRightRejective_op_iff, isRightRejective_iff_forall_exists_isRightApproximation_and_mono]
  constructor
  · intro h M
    obtain ⟨X, f, hf, hmono⟩ := h (Opposite.op M)
    exact ⟨X.unop, f.unop, (isRightApproximation_op_iff f.unop).mp (by
      simpa only [Quiver.Hom.op_unop] using hf), (unop_epi_iff f).mpr hmono⟩
  · intro h M
    obtain ⟨X, f, hf, hepi⟩ := h M.unop
    exact ⟨Opposite.op X, f.op, (isRightApproximation_op_iff f).mpr hf, (op_mono_iff f).mpr hepi⟩

attribute [to_dual existing IsLeftRejective] IsRightRejective
attribute [to_dual existing isLeftRejective_iff_forall_exists_isLeftApproximation_and_epi]
  isRightRejective_iff_forall_exists_isRightApproximation_and_mono

/-- The whole category is right rejective. -/
@[to_dual (attr := simp) isLeftRejective_top
  /-- The whole category is left rejective. -/]
theorem isRightRejective_top : (⊤ : ObjectProperty C).IsRightRejective :=
  (isRightRejective_iff_forall_exists_isRightApproximation_and_mono _).2 fun M ↦
    ⟨M, 𝟙 M, isRightApproximation_id (by simp), inferInstance⟩

end CategoryTheory.ObjectProperty
