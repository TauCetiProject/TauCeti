/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Image
public import Mathlib.Order.Interval.Set.Basic

/-!
# Points omitted by the inclusions between intervals

The canonical inclusions `Set.inclusion : Ioc a b → Icc a b` and `Set.inclusion : Ioo a b → Ioc a b`
each omit exactly one endpoint: a point of `Icc a b` lies outside the range of the first map
precisely when its value is `a`, and a point of `Ioc a b` lies outside the range of the second
precisely when its value is `b`.

## Main declarations

* `TauCeti.notMem_range_inclusion_Ioc_Icc_iff`: the inclusion `Ioc a b → Icc a b` omits exactly
  the points with value `a`.
* `TauCeti.notMem_range_inclusion_Ioo_Ioc_iff`: the inclusion `Ioo a b → Ioc a b` omits exactly
  the points with value `b`.
-/

public section

open Set

namespace TauCeti

/-- The canonical inclusion `Ioc a b → Icc a b` omits only points with underlying value `a`. -/
theorem notMem_range_inclusion_Ioc_Icc_iff {α : Type*} [PartialOrder α] {a b : α} (t : Icc a b) :
    t ∉ range (Set.inclusion (Ioc_subset_Icc_self : Ioc a b ⊆ Icc a b)) ↔ (t : α) = a := by
  simp only [Set.range_inclusion, mem_ofPred_eq, mem_Ioc, t.property.2, and_true]
  exact ⟨fun h => (eq_of_le_of_not_lt t.property.1 h).symm,
    fun h => by rw [h]; exact lt_irrefl a⟩

/-- The canonical inclusion `Ioo a b → Ioc a b` omits only points with underlying value `b`. -/
theorem notMem_range_inclusion_Ioo_Ioc_iff {α : Type*} [PartialOrder α] {a b : α} (t : Ioc a b) :
    t ∉ range (Set.inclusion (Ioo_subset_Ioc_self : Ioo a b ⊆ Ioc a b)) ↔ (t : α) = b := by
  simp only [Set.range_inclusion, mem_ofPred_eq, mem_Ioo, t.property.1, true_and]
  exact ⟨fun h => eq_of_le_of_not_lt t.property.2 h,
    fun h => by rw [h]; exact lt_irrefl b⟩

end TauCeti
