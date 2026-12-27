/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Interval sets in a preorder

This file collects intersection identities for intervals in a preorder, and consequences of
membership in the preimage of an `Ioo`, extending `Mathlib.Order.Interval.Set.Basic`.

* `Set.Ioi_inter_Icc_of_le`: when `b ≤ a`, the part of `Ioi a` inside `Icc b c` is `Ioc a c`.
* `Set.ne_of_mem_preimage_Ioo`: a level `c i` strictly between `f y` and `f x` separates `x`
  and `y`.
* `Set.Finite.toFinset_inter_Iic_inf`: the points of a set up to `a ⊓ b`, when those up to `b` are
  finitely many, are obtained by filtering the latter.
-/

public section

namespace Set

/-- When `b ≤ a`, the part of `Ioi a` inside `Icc b c` is `Ioc a c`. -/
theorem Ioi_inter_Icc_of_le {α : Type*} [Preorder α] {a b c : α} (h : b ≤ a) :
    Ioi a ∩ Icc b c = Ioc a c := by
  rw [← Ici_inter_Iic, ← inter_assoc, inter_eq_left.2 (Ioi_subset_Ici h), Ioi_inter_Iic]

/-- A level `c i` strictly between `f y` and `f x` separates `x` and `y`. -/
theorem ne_of_mem_preimage_Ioo {α β ι : Type*} [Preorder β] {f : α → β} {c : ι → β} {x y : α}
    (i : c ⁻¹' Ioo (f y) (f x)) : x ≠ y :=
  ne_of_apply_ne f (i.property.1.trans i.property.2).ne'

/-- If a set `s` has finitely many points up to `b`, then its points up to `a ⊓ b` are those up to
`b` which are at most `a`. -/
theorem Finite.toFinset_inter_Iic_inf {α : Type*} [SemilatticeInf α] {s : Set α} {a b : α}
    [DecidablePred (· ≤ a)] (hb : (s ∩ Iic b).Finite) (hab : (s ∩ Iic (a ⊓ b)).Finite) :
    hab.toFinset = hb.toFinset.filter (· ≤ a) := by
  ext x
  simp only [Finite.mem_toFinset, mem_inter_iff, mem_Iic, le_inf_iff, Finset.mem_filter]
  tauto

end Set
