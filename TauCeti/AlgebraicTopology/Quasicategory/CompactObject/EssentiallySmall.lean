/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Representatives
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import Mathlib.CategoryTheory.ObjectProperty.Retract
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful

/-!
# A small family representing all compact objects

At an accessibility cardinal the compact objects are retracts of a small family.
Local smallness bounds the possible idempotents, so the homotopy category of the
compact objects is essentially small. In particular, the compact quasicategory
has a small family of vertices meeting every equivalence class.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory]

/-- Local smallness of mapping spaces implies local smallness of the homotopy category. -/
theorem IsLocallySmall.locallySmall_homotopyCategory (C : SSet.{u}) [C.Quasicategory]
    [IsLocallySmall.{w} C] : CategoryTheory.LocallySmall.{w} C.HomotopyCategory where
  hom_small X Y := by
    induction X with | mk x => ?_
    induction Y with | mk y => ?_
    have := (IsLocallySmall.hasSmallSpaceModel.{w} x y).small_π₀
    exact small_of_injective (rightMappingSpace.π₀Equiv x y).symm.injective

private theorem essentiallySmall_of_retracts {D : Type*} [Category* D]
    [CategoryTheory.LocallySmall.{w} D] {ι : Type*} [Small.{w} ι] (s : ι → D)
    (h : ∀ x, ∃ i, Nonempty (Retract x (s i))) : EssentiallySmall.{w} D := by
  have htop : (ObjectProperty.ofObj s).retractClosure = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, r⟩ := h x
    exact ⟨_, ObjectProperty.ofObj_apply s i, r⟩
  rw [essentiallySmall_iff_objectPropertyEssentiallySmall_top, ← htop]
  infer_instance

private theorem nonempty_retract_of_map {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) [F.Full] [F.Faithful] {x y : D}
    (h : Nonempty (Retract (F.obj x) (F.obj y))) : Nonempty (Retract x y) := by
  obtain ⟨r⟩ := h
  exact ⟨⟨F.preimage r.i, F.preimage r.r, F.map_injective (by simp)⟩⟩

/-- At an accessibility cardinal the homotopy category of compact objects is
essentially small in the indexing universe. -/
theorem IsCardinalAccessible.essentiallySmall_compactObjects (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{w}) [IsCardinalAccessible C κ] :
    EssentiallySmall.{w} (C.compactObjects κ : SSet).HomotopyCategory := by
  obtain ⟨S, hS, hc, hg⟩ := exists_generators (C := C) (κ := κ)
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  rw [compactObjects_eq]
  let P := C.fullEnhancedSubcategory (IsCardinalCompact · κ)
  have := IsLocallySmall.locallySmall_homotopyCategory.{w} (P : SSet)
  let s : S → (P : SSet) _⦋0⦌ := fun y ↦ ⟨y.val,
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 (hc _ y.property)⟩
  apply essentiallySmall_of_retracts (fun y ↦ HomotopyCategory.mk (s y))
  intro x
  induction x with | mk x => ?_
  obtain ⟨y, hy, r⟩ := (hg.isCardinalCompact_iff hc x.val).1
    ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)
  exact ⟨⟨y, hy⟩, nonempty_retract_of_map (mapHomotopyCategory P.ι) r⟩

/-- A small family of vertices meets every equivalence class when the homotopy
category is essentially small. -/
theorem exists_small_representatives (C : SSet.{u}) [C.Quasicategory]
    [EssentiallySmall.{w} C.HomotopyCategory] :
    ∃ S : Set (C _⦋0⦌), Small.{w} S ∧
      ∀ x, ∃ y ∈ S, ∃ e : Edge x y, e.IsEquivalence := by
  let E := equivSmallModel.{w} C.HomotopyCategory
  let s := fun y ↦ objEquiv (E.inverse.obj y)
  refine ⟨Set.range s, inferInstance, fun x ↦ ⟨_, ⟨E.functor.obj (mk x), rfl⟩, ?_⟩⟩
  exact nonempty_iso_mk_iff.1 ⟨E.unitIso.app (mk x)⟩

/-- A locally small quasicategory with essentially small homotopy category is
categorically equivalent to a locally small quasicategory with a small set of vertices.
This reduction does not yet shrink the higher simplices. -/
theorem exists_equivalence_small_vertices (C : SSet.{u}) [C.Quasicategory]
    [IsLocallySmall.{w} C] [EssentiallySmall.{w} C.HomotopyCategory] :
    ∃ D : QCat.{u}, Small.{w} (D.obj _⦋0⦌) ∧ IsLocallySmall.{w} D.obj ∧
      Nonempty (Bicategory.Equivalence D (⟨C, inferInstance⟩ : QCat.{u})) := by
  obtain ⟨S, hS, h⟩ := exists_small_representatives.{w} C
  obtain ⟨e, _⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1
    (QCat.isCategoricalEquivalence_fullEnhancedSubcategory_ι (· ∈ S) h)
  exact ⟨⟨C.fullEnhancedSubcategory (· ∈ S), inferInstance⟩,
    small_of_injective (fullEnhancedSubcategory.verticesEquiv (· ∈ S)).injective,
    isLocallySmall_fullEnhancedSubcategory C (· ∈ S), ⟨e⟩⟩

/-- Compact objects at an accessibility cardinal admit a categorically equivalent
model with a small set of vertices and small mapping spaces. -/
theorem IsCardinalAccessible.exists_equivalence_compactObjects (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{w}) [IsCardinalAccessible C κ] :
    ∃ D : QCat.{u}, Small.{w} (D.obj _⦋0⦌) ∧ IsLocallySmall.{w} D.obj ∧
      Nonempty (Bicategory.Equivalence D (⟨C.compactObjects κ, inferInstance⟩ : QCat.{u})) := by
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  have := essentiallySmall_compactObjects C κ
  have : IsLocallySmall.{w} (C.compactObjects κ : SSet) := by
    rw [compactObjects_eq]
    infer_instance
  exact exists_equivalence_small_vertices _

end SSet
