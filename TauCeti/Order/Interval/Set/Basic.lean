/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Basic

/-!
# Interval sets in a preorder

This file collects intersection identities for intervals in a preorder, consequences of membership
in an `Ioo`, and the characterization of minimal and maximal elements of a partial order by their
principal ideals and filters, extending `Mathlib.Order.Interval.Set.Basic`.

* `Set.Ioi_inter_Icc_of_le`: when `b ≤ a`, the part of `Ioi a` inside `Icc b c` is `Ioc a c`.
* `Set.ne_of_mem_Ioo_apply`: a value strictly between `f y` and `f x` separates `x` and `y`.
* `Set.subsingleton_Iic_iff`, `Set.subsingleton_Ici_iff`: `Iic a` has at most one element exactly
  when `a` is minimal, and `Ici a` exactly when `a` is maximal.
-/

public section

namespace Set

/-- When `b ≤ a`, the part of `Ioi a` inside `Icc b c` is `Ioc a c`. -/
theorem Ioi_inter_Icc_of_le {α : Type*} [Preorder α] {a b c : α} (h : b ≤ a) :
    Ioi a ∩ Icc b c = Ioc a c := by
  rw [← Ici_inter_Iic, ← inter_assoc, inter_eq_left.2 (Ioi_subset_Ici h), Ioi_inter_Iic]

/-- A value strictly between `f y` and `f x` separates `x` and `y`. -/
theorem ne_of_mem_Ioo_apply {α β : Type*} [Preorder β] {f : α → β} {b : β} {x y : α}
    (h : b ∈ Ioo (f y) (f x)) : x ≠ y :=
  ne_of_apply_ne f (h.1.trans h.2).ne'

/-- The principal ideal of `a` has at most one element exactly when `a` is minimal. -/
@[to_dual (attr := simp)
/-- The principal filter of `a` has at most one element exactly when `a` is maximal. -/]
theorem subsingleton_Iic_iff {α : Type*} [PartialOrder α] {a : α} :
    (Iic a).Subsingleton ↔ IsMin a :=
  ⟨fun h _ hb => (h self_mem_Iic hb).le, fun h => h.Iic_eq ▸ subsingleton_singleton⟩

end Set
