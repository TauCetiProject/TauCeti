/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic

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
* `Function.nodup_map_iterate_range_minimalPeriod`: for any self-map, the list
  `[a, f a, …, f^(k - 1) a]` has no repetitions. This is `Function.nodup_periodicOrbit` for the
  list underlying the periodic orbit.
* `Equiv.Perm.mem_map_iterate_range_minimalPeriod_iff`: for a permutation `σ` of a finite type,
  the members of the list `[a, σ a, …, σ^(k - 1) a]` are the points on the cycle of `a`.
* `Equiv.Perm.exists_minimalPeriod_eq_succ`,
  `Equiv.Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod`: under a permutation of a finite
  type every point has positive minimal period, and does not return to itself before it.
-/

public section

open Function

namespace Function

variable {α : Type*}

/-- The iterates of a point `a` under a self-map `f` below the minimal period of `a` are pairwise
distinct: the list `[a, f a, …, f^(k - 1) a]` underlying the periodic orbit of `a` has no
repetitions. -/
theorem nodup_map_iterate_range_minimalPeriod (f : α → α) (a : α) :
    ((List.range (minimalPeriod f a)).map fun i => f^[i] a).Nodup := by
  simpa only [periodicOrbit_def, Cycle.nodup_coe_iff] using nodup_periodicOrbit (f := f) (x := a)

end Function

namespace Equiv.Perm

/-- The minimal period of a point under a permutation of a finite type is a successor. -/
theorem exists_minimalPeriod_eq_succ {α : Type*} [Finite α] (σ : Perm α) (i : α) :
    ∃ p, minimalPeriod σ i = p + 1 :=
  Nat.exists_eq_add_one_of_ne_zero
    (minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)).ne'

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

end Equiv.Perm
