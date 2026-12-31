/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Products of object properties

Given a property `Q i` of objects of `C i` for every `i`, the property `ObjectProperty.pi Q` of
objects of the product category `∀ i, C i` holds for the families all of whose components satisfy
the given properties. It is small when the index type and all `Q i` are.
-/

public section

namespace CategoryTheory

universe w v u t

namespace ObjectProperty

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- The property of families `X : ∀ i, C i` such that `X i` satisfies `Q i` for every `i`. -/
protected def pi (Q : ∀ i, ObjectProperty (C i)) : ObjectProperty (∀ i, C i) :=
  fun X => ∀ i, Q i (X i)

@[simp]
lemma pi_iff (Q : ∀ i, ObjectProperty (C i)) (X : ∀ i, C i) :
    ObjectProperty.pi Q X ↔ ∀ i, Q i (X i) :=
  Iff.rfl

/-- If the index type is small, then a product of small object properties is small. -/
instance small_pi (Q : ∀ i, ObjectProperty (C i)) [Small.{w} I]
    [∀ i, ObjectProperty.Small.{w} (Q i)] :
    ObjectProperty.Small.{w} (ObjectProperty.pi Q) := by
  -- The objects satisfying the property are the values of a family indexed by a small type.
  have h : ObjectProperty.pi Q =
      ObjectProperty.ofObj (fun (x : ∀ i, Subtype (Q i)) => fun i => (x i).val) := by
    ext X
    rw [ObjectProperty.ofObj_iff, pi_iff]
    exact ⟨fun hX => ⟨fun i => ⟨X i, hX i⟩, rfl⟩, by rintro ⟨x, rfl⟩ i; exact (x i).property⟩
  rw [h]
  infer_instance

end ObjectProperty

end CategoryTheory
