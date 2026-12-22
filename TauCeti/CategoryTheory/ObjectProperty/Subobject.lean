/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Order.Minimal
import Mathlib.Order.SupClosed

/-!
# The greatest subobject of a Noetherian object with a given property

Let `P` be a property of objects of a category with images, equalizers and binary coproducts, and
suppose that `P` is closed under quotients and binary coproducts. Then the join of two subobjects
satisfying `P` satisfies `P` (`CategoryTheory.ObjectProperty.prop_subobject_sup`). If `P` also
contains a zero object, every Noetherian object has a greatest subobject satisfying `P`
(`CategoryTheory.ObjectProperty.exists_isGreatest_subobject`). For the torsion class of a torsion
theory, this is the torsion subobject.

Mathlib's `CategoryTheory.ObjectProperty.prop_subobjectSSup` is the version for arbitrary joins; it
needs all small coproducts, but no chain condition.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C] [HasImages C] [HasEqualizers C] [HasBinaryCoproducts C]
  (P : ObjectProperty C) [P.IsClosedUnderQuotients] [P.IsClosedUnderBinaryCoproducts]

/-- For `P` closed under quotients and binary coproducts, the join of two subobjects satisfying `P`
satisfies `P`. -/
lemma prop_subobject_sup {X : C} {S T : Subobject X} (hS : P (S : C)) (hT : P (T : C)) :
    P ((S ⊔ T : Subobject X) : C) := by
  rw [Subobject.sup_eq_imageSubobject]
  exact P.prop_of_iso (imageSubobjectIso _).symm
    (P.prop_of_epi (factorThruImage _) (P.prop_coprod _ _ hS hT))

/-- For `P` closed under quotients and binary coproducts and containing a zero object, a Noetherian
object has a greatest subobject satisfying `P`. -/
theorem exists_isGreatest_subobject [P.ContainsZero] (X : C) [IsNoetherianObject X] :
    ∃ S : Subobject X, IsGreatest {T : Subobject X | P (T : C)} S := by
  obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
  have := hZ.isTerminal.mono_from (hZ.to_ X)
  obtain ⟨S, hS⟩ := exists_maximal_of_wellFoundedGT (· ∈ {T : Subobject X | P (T : C)})
    ⟨Subobject.mk (hZ.to_ X), P.prop_of_iso (Subobject.underlyingIso _).symm hPZ⟩
  have hsup : SupClosed {T : Subobject X | P (T : C)} := fun _ h _ h' ↦ P.prop_subobject_sup h h'
  exact ⟨S, hsup.directedOn.maximal_iff_isGreatest.1 hS⟩

end CategoryTheory.ObjectProperty
