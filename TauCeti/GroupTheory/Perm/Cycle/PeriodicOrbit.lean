/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.GroupAction.Period
import TauCeti.Data.Setoid.ClassList

/-!
# The periodic orbit of a point under a permutation of a finite type

For a self-map `f` and a point `a`, Mathlib's `Function.periodicOrbit f a` is the cycle
`[a, f a, …, f^(k - 1) a]`, where `k` is the minimal period `Function.minimalPeriod f a` of `a`.
For a permutation `σ` of a finite type every point is periodic, and
`Equiv.Perm.mem_periodicOrbit_iff_sameCycle` identifies the points of this cycle with the points
`x` such that `σ.SameCycle a x`. This gives an enumeration without repetitions of the cycle of `a`
by the iterates of `a` below its minimal period.

## Main results

* `Equiv.Perm.mem_periodicOrbit_iff_sameCycle`: the periodic orbit of `a` under a permutation of
  a finite type consists of the points on the cycle of `a`.
* `Equiv.Perm.mem_map_iterate_range_minimalPeriod_iff`: for a permutation `σ` of a finite type,
  the members of the list `[a, σ a, …, σ^(k - 1) a]` are the points on the cycle of `a`.
* `Equiv.Perm.SameCycle.mem_of_forall_apply_mem`: a set mapped into itself by a permutation of
  a finite type contains the cycle of each of its elements.
* `Equiv.Perm.exists_nodup_flatten_forall_mem_iff_sameCycle`: a set mapped into itself by a
  permutation of a finite type is enumerated without repetitions by a list of lists, one for
  each cycle meeting it. This turns a statement about the cycles of `σ` in the set into one
  about an ordered partition of the set, as needed for ordered products in a noncommutative
  group. It is the case of the cycle relation of `Setoid.exists_nodup_flatten_forall_mem_iff`.
* `Equiv.Perm.exists_minimalPeriod_eq_succ`,
  `Equiv.Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod`: under a permutation of a finite
  type every point has positive minimal period, and does not return to itself before it.
* `Equiv.Perm.minimalPeriod_symm`: a permutation and its inverse have the same minimal periods.
-/

public section

open Function

namespace Equiv.Perm

/-- The minimal period of a point under a permutation of a finite type is a successor. -/
theorem exists_minimalPeriod_eq_succ {α : Type*} [Finite α] (σ : Perm α) (i : α) :
    ∃ p, minimalPeriod σ i = p + 1 :=
  Nat.exists_eq_add_one_of_ne_zero
    (minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)).ne'

/-- A point has the same minimal period under a permutation and under its inverse. -/
@[simp]
theorem minimalPeriod_symm {α : Type*} (σ : Perm α) (i : α) :
    minimalPeriod σ.symm i = minimalPeriod σ i := by
  simpa only [← coe_inv, MulAction.period_eq_minimalPeriod, Perm.smul_def]
    using MulAction.period_inv σ i

/-- Under a permutation, a point does not return to itself before its minimal period. -/
theorem pow_apply_ne_self_of_pos_of_lt_minimalPeriod {α : Type*} {σ : Perm α} {i : α}
    {j : ℕ} (hj : j ≠ 0) (hjp : j < minimalPeriod σ i) : (σ ^ j) i ≠ i := fun h ↦
  not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj hjp <| by
    rwa [IsPeriodicPt, IsFixedPt, iterate_eq_pow]

variable {α : Type*} [Finite α] {σ : Perm α} {a x : α}

/-- For a permutation `σ` of a finite type, the periodic orbit of `a` consists of the points on
the cycle of `a`. -/
theorem mem_periodicOrbit_iff_sameCycle : x ∈ periodicOrbit σ a ↔ σ.SameCycle a x := by
  rw [mem_periodicOrbit_iff (σ.injective.mem_periodicPts a)]
  exact ⟨fun ⟨n, hn⟩ => hn ▸ (SameCycle.refl σ a).pow_right, fun h => h.exists_nat_pow_eq⟩

/-- For a permutation `σ` of a finite type, the iterates of `a` below its minimal period are the
points on the cycle of `a`. -/
theorem mem_map_iterate_range_minimalPeriod_iff :
    x ∈ (List.range (minimalPeriod σ a)).map (fun i => (⇑σ)^[i] a) ↔ σ.SameCycle a x := by
  rw [← mem_periodicOrbit_iff_sameCycle, periodicOrbit_def, Cycle.mem_coe_iff]

/-- A set mapped into itself by a permutation of a finite type contains the cycle of each of
its elements. -/
theorem SameCycle.mem_of_forall_apply_mem {s : Set α} (hs : ∀ a ∈ s, σ a ∈ s)
    (h : σ.SameCycle a x) (ha : a ∈ s) : x ∈ s := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  rw [← iterate_eq_pow]
  exact Set.MapsTo.iterate hs i ha

/-- **Enumeration of the cycles meeting a stable set.** Let `σ` be a permutation of a finite type
and `s` a set mapped into itself by `σ`. There is a list of lists `L` whose concatenation
enumerates the elements of `s` without repetitions and each of whose members enumerates the cycle
of `σ` through one of its elements. -/
theorem exists_nodup_flatten_forall_mem_iff_sameCycle (σ : Perm α) {s : Set α}
    (hs : ∀ a ∈ s, σ a ∈ s) :
    ∃ L : List (List α), L.flatten.Nodup ∧ (∀ a, a ∈ L.flatten ↔ a ∈ s) ∧
      ∀ l ∈ L, ∃ a ∈ s, ∀ b, b ∈ l ↔ σ.SameCycle a b := by
  classical
  cases nonempty_fintype α
  -- Enumerate `s` class by class for the cycle relation.
  obtain ⟨L, hL, hLs, hLenum⟩ := (SameCycle.setoid σ).exists_nodup_flatten_forall_mem_iff
    (s := s) (enum := fun a => (Finset.univ.filter (σ.SameCycle a)).toList)
    (fun a ha b h => SameCycle.mem_of_forall_apply_mem hs h ha) (fun a _ => Finset.nodup_toList _)
    (fun a _ b => Finset.mem_toList.trans (Finset.mem_filter_univ b))
  refine ⟨L, hL, hLs, fun l hl => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hLenum l hl
  exact ⟨a, ha, fun b => by simp⟩

end Equiv.Perm
