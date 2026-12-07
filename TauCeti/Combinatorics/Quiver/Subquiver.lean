/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Combinatorics.Quiver.Prefunctor
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Set.Basic

/-!
# Wide subquivers on the original object type

`Quiver.wideSubquiver` reads Mathlib's wide-subquiver structure as an explicitly supplied
quiver on the original objects, with its inclusion prefunctor. This is useful when several
quivers on one object type occur together.

`CategoryTheory.Category.nonIdSubquiver` retains precisely the nonidentity morphisms of a
category. Its hom-types are empty at objects with subsingleton endomorphisms.
-/

public section

universe u h

namespace Quiver

variable {O : Type u}

/-- A wide subquiver viewed as an explicit quiver structure on the original object type `O`,
avoiding competing global `Quiver` instances on `O`. Exposed and instance-reducible so
path and hom types compute as subtypes of the ambient generating arrows. -/
@[instance_reducible, expose]
def wideSubquiver (Q : Quiver.{h} O) (S : @WideSubquiver O Q) : Quiver.{h} O :=
  @WideSubquiver.quiver O Q S

/-- The inclusion prefunctor from a wide subquiver into the ambient quiver. Exposed so
prefunctor object and arrow maps compute in dependent path boundaries. -/
@[expose]
def wideSubquiverIncl (Q : Quiver.{h} O) (S : @WideSubquiver O Q) :
    @Prefunctor O (wideSubquiver Q S) O Q :=
  @Prefunctor.mk O (wideSubquiver Q S) O Q id (fun {_ _} f ↦ f.val)

@[simp]
theorem wideSubquiverIncl_obj (Q : Quiver.{h} O) (S : @WideSubquiver O Q) (a : O) :
    @Prefunctor.obj O (wideSubquiver Q S) O Q (wideSubquiverIncl Q S) a = a := (rfl)

@[simp]
theorem wideSubquiverIncl_map (Q : Quiver.{h} O) (S : @WideSubquiver O Q) {a b : O}
    (f : @Quiver.Hom O (wideSubquiver Q S) a b) :
    @Prefunctor.map O (wideSubquiver Q S) O Q (wideSubquiverIncl Q S) a b f = f.val := (rfl)

end Quiver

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
theorem isEmpty_wideSubquiver_nonIdSubquiver (C : Category.{h} O) [Subsingleton O] (a b : O)
    [Subsingleton (@Quiver.Hom O C.toQuiver a b)] :
    IsEmpty (@Quiver.Hom O (Quiver.wideSubquiver C.toQuiver (nonIdSubquiver C)) a b) := by
  obtain rfl : a = b := Subsingleton.elim a b
  exact isEmpty_wideSubquiver_nonIdSubquiver_self C a

end CategoryTheory.Category
