/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Retracts of copowers of members of a family

For a family `Θ`, take all coproducts of copies of a single `Θ i`, then close under
retracts. In a module category this gives the union of the classes `Add (Θ i)`.
Only these copowers need to exist. A functor preserving them transports the property.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w

variable {C D I : Type*} [Category* C] [Category* D]

namespace TauCeti

variable (Θ : I → C) [∀ (i : I) (J : Type w), HasCoproduct fun _ : J ↦ Θ i]

/-- Retracts of coproducts of copies of one member of `Θ`. The index `i` is fixed
within each coproduct, whose indexing type can be any type in universe `w`. -/
abbrev retractsOfCopowers : ObjectProperty C :=
  (ObjectProperty.ofObj fun p : I × Type w ↦ ∐ fun _ : p.2 ↦ Θ p.1).retractClosure

variable {Θ} in
/-- Membership amounts to choosing a label, an index type and a retraction. -/
theorem retractsOfCopowers_iff {X : C} :
    retractsOfCopowers.{w} Θ X ↔ ∃ (i : I) (J : Type w),
      Nonempty (Retract X (∐ fun _ : J ↦ Θ i)) := by
  constructor
  · rintro ⟨_, ⟨⟨i, J⟩⟩, h⟩
    exact ⟨i, J, h⟩
  · rintro ⟨i, J, h⟩
    exact ⟨_, ⟨(i, J)⟩, h⟩

/-- The original family, up to isomorphism, is contained in the retracts of its copowers. -/
theorem isoClosure_ofObj_le_retractsOfCopowers :
    (ObjectProperty.ofObj Θ).isoClosure ≤ retractsOfCopowers.{w} Θ := by
  rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
  exact fun i ↦ retractsOfCopowers_iff.mpr
    ⟨i, PUnit, ⟨(coproductUniqueIso (fun _ : PUnit.{w + 1} ↦ Θ i)).symm.retract⟩⟩

end TauCeti

open TauCeti

/-- A functor preserving the copowers of each member of a family carries their
retracts to retracts of copowers of the image family. -/
theorem CategoryTheory.Functor.retractsOfCopowers_le_inverseImage (F : C ⥤ D) (Θ : I → C)
    [∀ (i : I) (J : Type w), HasCoproduct fun _ : J ↦ Θ i]
    [∀ (i : I) (J : Type w), HasCoproduct fun _ : J ↦ F.obj (Θ i)]
    [∀ (i : I) (J : Type w), PreservesColimit (Discrete.functor fun _ : J ↦ Θ i) F] :
    retractsOfCopowers.{w} Θ ≤ (retractsOfCopowers.{w} (fun i ↦ F.obj (Θ i))).inverseImage F := by
  intro X hX
  obtain ⟨i, J, ⟨r⟩⟩ := retractsOfCopowers_iff.mp hX
  exact (retractsOfCopowers_iff.{w} (Θ := fun i ↦ F.obj (Θ i))).mpr
    ⟨i, J, ⟨(r.map F).trans (PreservesCoproduct.iso F (fun _ : J ↦ Θ i)).retract⟩⟩
