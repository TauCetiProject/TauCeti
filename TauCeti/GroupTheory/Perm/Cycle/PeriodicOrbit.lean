/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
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
* `Equiv.Perm.SameCycle.mem_range_pow_of_pow_eq`, `Equiv.Perm.finite_sameCycle_of_pow_eq`, and
  `Equiv.Perm.exists_pos_pow_apply_eq`: on an arbitrary type, the cycle of a periodic point is
  contained in the finite range of its first `m` powers, and on a finite type every point has a
  positive period.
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

/-- Any element in the same cycle as a periodic point `d` with `(f ^ m) d = d` (`0 < m`) is one of
`(f ^ j) d` for `j : Fin m`. -/
theorem SameCycle.mem_range_pow_of_pow_eq {D : Type*} {f : Perm D} {d x : D} {m : ℕ}
    (hm : 0 < m) (hfm : (f ^ m) d = d) (h : f.SameCycle d x) :
    x ∈ Set.range (fun j : Fin m ↦ (f ^ (j : ℕ)) d) := by
  obtain ⟨i, rfl⟩ := h
  have hp : Function.IsPeriodicPt (f • ·) m d := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, smul_def, iterate_eq_pow] using hfm
  have hp_pos : 0 < Function.minimalPeriod (f • ·) d :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨m, hm, hp⟩
  have hmod_nonneg : 0 ≤ i % (Function.minimalPeriod (f • ·) d : ℤ) :=
    Int.emod_nonneg i (Int.natCast_ne_zero.mpr hp_pos.ne')
  have hmod_lt : (i % (Function.minimalPeriod (f • ·) d : ℤ)).toNat < m := by
    have hlt := Int.emod_lt_of_pos i (Int.natCast_pos.mpr hp_pos)
    have hle := hp.minimalPeriod_le hm
    omega
  refine ⟨⟨(i % (Function.minimalPeriod (f • ·) d : ℤ)).toNat, hmod_lt⟩, ?_⟩
  dsimp only
  rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
  simpa [smul_def] using MulAction.zpow_smul_mod_minimalPeriod f d i

/-- The cycle of a periodic point is finite. -/
theorem finite_sameCycle_of_pow_eq {D : Type*} {f : Perm D} {d : D} {m : ℕ}
    (hm : 0 < m) (hfm : (f ^ m) d = d) :
    {x | f.SameCycle d x}.Finite :=
  (Set.finite_range _).subset fun _ hx ↦ hx.mem_range_pow_of_pow_eq hm hfm

/-- Every point has a positive period under a permutation of a finite type. -/
theorem exists_pos_pow_apply_eq {D : Type*} [Finite D] (f : Perm D) (d : D) :
    ∃ k, 0 < k ∧ (f ^ k) d = d := by
  obtain ⟨k, hk, hkd⟩ := f.injective.mem_periodicPts d
  exact ⟨k, hk, by rwa [← iterate_eq_pow]⟩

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
