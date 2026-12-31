/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Products of retracts

If a class is closed under binary products, so is its retract closure. If a class is closed under
binary products and retracts, it contains a binary biproduct exactly when it contains both
summands. If it is closed under finite products and retracts, it contains a finite biproduct
exactly when it contains every summand.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C] [HasBinaryProducts C] (P : ObjectProperty C)

instance [P.IsClosedUnderBinaryProducts] : P.retractClosure.IsClosedUnderBinaryProducts := by
  apply isClosedUnderBinaryProducts_of_exists_isLimit
  rintro X Y ⟨X', hX, ⟨e⟩⟩ ⟨Y', hY, ⟨f⟩⟩
  refine ⟨_, ⟨limit.isLimit (Limits.pair X Y)⟩, prop_retractClosure (P.prop_prod X' Y' hX hY) ?_⟩
  exact { i := prod.map e.i f.i, r := prod.map e.r f.r, retract := by simp [prod.map_map] }

omit [HasBinaryProducts C] in
/-- For a class closed under binary products and retracts, a biproduct lies in the class exactly
when both summands do. -/
theorem prop_biprod_iff [HasZeroMorphisms C] [P.IsClosedUnderBinaryProducts]
    [P.IsStableUnderRetracts] (X Y : C) [HasBinaryBiproduct X Y] :
    P (X ⊞ Y) ↔ P X ∧ P Y :=
  ⟨fun h ↦ ⟨P.prop_of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ h,
    P.prop_of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ h⟩,
    fun h ↦ P.prop_biprod_of_isClosedUnderBinaryProducts h.1 h.2⟩

omit [HasBinaryProducts C] in
/-- For a class closed under finite products and retracts, a finite biproduct lies in the class
exactly when every summand does. -/
theorem prop_biproduct_iff [HasZeroMorphisms C] [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts] {ι : Type*} [Finite ι] {X : ι → C} [HasBiproduct X] :
    P (⨁ X) ↔ ∀ i, P (X i) :=
  ⟨IsStableUnderRetracts.of_biproduct P X, P.prop_of_isLimit_fan (biproduct.isLimit X)⟩

end CategoryTheory.ObjectProperty
