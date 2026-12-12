/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import TauCeti.Combinatorics.Quiver.Subquiver

/-!
# The wide subquiver of nonidentity morphisms

`CategoryTheory.Category.nonIdSubquiver` retains precisely the nonidentity morphisms of a
category. Its hom-types are empty at objects with subsingleton endomorphisms.
-/

public section

universe u h

namespace CategoryTheory.Category

variable {O : Type u}

/-- The wide subquiver of nonidentity morphisms in an explicitly supplied category `C`:
every morphism between distinct objects is retained, and an endomorphism is retained if and
only if it is not the identity. -/
def nonIdSubquiver (C : Category.{h} O) : @WideSubquiver O C.toQuiver :=
  fun a b ↦ { f : @Quiver.Hom O C.toQuiver a b |
    ∀ hab : a = b, f ≠ hab ▸ @CategoryStruct.id O C.toCategoryStruct a }

theorem mem_nonIdSubquiver_iff (C : Category.{h} O) {a b : O} (f : @Quiver.Hom O C.toQuiver a b) :
    f ∈ nonIdSubquiver C a b ↔
      ∀ hab : a = b, f ≠ hab ▸ @CategoryStruct.id O C.toCategoryStruct a := Iff.rfl

@[simp]
theorem mem_nonIdSubquiver_self_iff (C : Category.{h} O) {a : O}
    (f : @Quiver.Hom O C.toQuiver a a) :
    f ∈ nonIdSubquiver C a a ↔ f ≠ @CategoryStruct.id O C.toCategoryStruct a :=
  ⟨fun h ↦ h rfl, fun h _ ↦ h⟩

theorem id_notMem_nonIdSubquiver (C : Category.{h} O) (a : O) :
    @CategoryStruct.id O C.toCategoryStruct a ∉ nonIdSubquiver C a a := by
  simp

theorem mem_nonIdSubquiver_of_ne (C : Category.{h} O) {a b : O} (hab : a ≠ b)
    (f : @Quiver.Hom O C.toQuiver a b) : f ∈ nonIdSubquiver C a b :=
  fun h ↦ (hab h).elim

/-- At an object with a unique endomorphism, the nonidentity wide subquiver has no loops. -/
theorem nonIdSubquiver_self_eq_empty_of_subsingleton (C : Category.{h} O) (a : O)
    [Subsingleton (@Quiver.Hom O C.toQuiver a a)] :
    nonIdSubquiver C a a = ∅ := by
  ext f
  simp [Subsingleton.elim f (@CategoryStruct.id O C.toCategoryStruct a)]

/-- At an object with a unique endomorphism, the nonidentity subquiver has empty endomorphism
type. -/
instance isEmpty_wideSubquiver_nonIdSubquiver_self (C : Category.{h} O) (a : O)
    [Subsingleton (@Quiver.Hom O C.toQuiver a a)] :
    IsEmpty (@Quiver.Hom O (Quiver.wideSubquiver C.toQuiver (nonIdSubquiver C)) a a) :=
  Set.isEmpty_coe_sort.2
    (nonIdSubquiver_self_eq_empty_of_subsingleton C a)

/-- On a subsingleton object type with subsingleton hom-types, the nonidentity subquiver
has empty hom-type from `a` to `b`. -/
instance isEmpty_wideSubquiver_nonIdSubquiver (C : Category.{h} O) [Subsingleton O] (a b : O)
    [Subsingleton (@Quiver.Hom O C.toQuiver a b)] :
    IsEmpty (@Quiver.Hom O (Quiver.wideSubquiver C.toQuiver (nonIdSubquiver C)) a b) := by
  obtain rfl : a = b := Subsingleton.elim a b
  exact isEmpty_wideSubquiver_nonIdSubquiver_self C a

end CategoryTheory.Category
