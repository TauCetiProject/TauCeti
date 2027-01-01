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

This file collects intersection identities for intervals in a preorder, consequences of membership
in an `Ioo`, and the characterization of minimal and maximal elements of a partial order by their
principal ideals and filters, extending `Mathlib.Order.Interval.Set.Basic`.

* `Set.Ioi_inter_Icc_of_le`: when `b ≤ a`, the part of `Ioi a` inside `Icc b c` is `Ioc a c`.
* `Set.ne_of_mem_Ioo_apply`: a value strictly between `f y` and `f x` separates `x` and `y`.
* `Set.isEmpty_Iio_bot`, `Set.isEmpty_Ioi_top`: there is nothing below `⊥` and nothing above `⊤`.
* `Set.subsingleton_Iic_iff`, `Set.subsingleton_Ici_iff`: `Iic a` has at most one element exactly
  when `a` is minimal, and `Ici a` exactly when `a` is maximal.
* `Set.Iio_eq_singleton_of_forall_eq_or_eq`, `TauCeti.isMin_of_forall_eq_or_eq`: if `x < y` and
  every element is `x` or `y`, then `Iio y = {x}` and `x` is minimal.
* `Set.Finite.toFinset_inter_Iic_inf`: the points of a set up to `a ⊓ b`, when those up to `b` are
  finitely many, are obtained by filtering the latter.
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

/-- There is no element below the bottom element. -/
instance isEmpty_Iio_bot {α : Type*} [Preorder α] [OrderBot α] : IsEmpty (Iio (⊥ : α)) :=
  ⟨fun a ↦ not_lt_bot a.property⟩

/-- There is no element above the top element. -/
instance isEmpty_Ioi_top {α : Type*} [Preorder α] [OrderTop α] : IsEmpty (Ioi (⊤ : α)) :=
  ⟨fun a ↦ not_top_lt a.property⟩

/-- The principal ideal of `a` has at most one element exactly when `a` is minimal. -/
@[to_dual (attr := simp)
/-- The principal filter of `a` has at most one element exactly when `a` is maximal. -/]
theorem subsingleton_Iic_iff {α : Type*} [PartialOrder α] {a : α} :
    (Iic a).Subsingleton ↔ IsMin a :=
  ⟨fun h _ hb => (h self_mem_Iic hb).le, fun h => h.Iic_eq ▸ subsingleton_singleton⟩

/-- If a set `s` has finitely many points up to `b`, then its points up to `a ⊓ b` are those up to
`b` which are at most `a`. -/
theorem Finite.toFinset_inter_Iic_inf {α : Type*} [SemilatticeInf α] {s : Set α} {a b : α}
    [DecidablePred (· ≤ a)] (hb : (s ∩ Iic b).Finite) (hab : (s ∩ Iic (a ⊓ b)).Finite) :
    hab.toFinset = hb.toFinset.filter (· ≤ a) := by
  ext x
  simp only [Finite.mem_toFinset, mem_inter_iff, mem_Iic, le_inf_iff, Finset.mem_filter]
  tauto

/-- If `x < y` and every element is `x` or `y`, then `x` is the unique strict predecessor of `y`. -/
theorem Iio_eq_singleton_of_forall_eq_or_eq {α : Type*} [Preorder α] {x y : α} (hxy : x < y)
    (h : ∀ z, z = x ∨ z = y) : Iio y = {x} := by
  ext z
  constructor
  · intro hz
    rcases h z with rfl | rfl
    · exact mem_singleton _
    · exact (lt_irrefl _ hz).elim
  · rintro rfl
    exact hxy

end Set

namespace TauCeti

/-- If `x < y` and every element is `x` or `y`, then `x` is minimal. -/
theorem isMin_of_forall_eq_or_eq {α : Type*} [Preorder α] {x y : α} (hxy : x < y)
    (h : ∀ z, z = x ∨ z = y) : IsMin x := by
  intro z hzx
  rcases h z with rfl | rfl
  · exact le_rfl
  · exact (hxy.not_ge hzx).elim

end TauCeti
