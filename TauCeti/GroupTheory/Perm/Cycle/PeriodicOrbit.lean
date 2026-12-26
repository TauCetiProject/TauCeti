/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.Order.Interval.Set.Nat
import TauCeti.GroupTheory.Perm.Basic

/-!
# The periodic orbit of a point under a permutation

For a self-map `f` and a point `a`, Mathlib's `Function.periodicOrbit f a` is the cycle
`[a, f a, …, f^(k - 1) a]`, where `k` is the minimal period `Function.minimalPeriod f a` of `a`.
If `a` is a periodic point of a permutation `σ`, then
`Equiv.Perm.mem_periodicOrbit_iff_sameCycle` identifies the points of this cycle with the points
`x` such that `σ.SameCycle a x`. This gives an enumeration without repetitions of the cycle of `a`
by the iterates of `a` below its minimal period. For a permutation of a finite type every point is
periodic, by `Function.Injective.mem_periodicPts`.

## Main results

* `Equiv.Perm.mem_periodicOrbit_iff_sameCycle`: the periodic orbit of a periodic point `a` of a
  permutation consists of the points on the cycle of `a`.
* `Equiv.Perm.mem_map_iterate_range_minimalPeriod_iff`: for a periodic point `a` of a permutation
  `σ`, the members of the list `[a, σ a, …, σ^(k - 1) a]` are the points on the cycle of `a`.
* `Equiv.Perm.image_iterate_Iio_minimalPeriod`: for a permutation of any type and a periodic point
  `a`, the points `a, σ a, …, σ^(k - 1) a` are those on the cycle of `a`, which is therefore finite
  (`Equiv.Perm.finite_setOf_sameCycle_of_mem_periodicPts`).
* `Equiv.Perm.SameCycle.mem_of_forall_apply_mem`: a set mapped into itself by a permutation of
  a finite type contains the cycle of each of its elements.
* `Equiv.Perm.exists_minimalPeriod_eq_succ`,
  `Equiv.Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod`: under a permutation of a finite
  type every point has positive minimal period, and does not return to itself before it.
* `Equiv.Perm.minimalPeriod_symm`: a permutation and its inverse have the same minimal periods.
* `Equiv.Perm.zpow_apply_eq_self_iff_minimalPeriod_dvd`,
  `Equiv.Perm.zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd`: two integer powers of a
  permutation agree at a point exactly when their exponents are congruent modulo its minimal
  period.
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

/-- The cycle of a permutation through a periodic point is finite. -/
theorem finite_setOf_sameCycle_of_mem_periodicPts {α : Type*} {σ : Perm α} {a : α}
    (ha : a ∈ periodicPts σ) : {x | σ.SameCycle a x}.Finite := by
  refine Set.finite_of_ncard_ne_zero ?_
  rw [ncard_setOf_sameCycle]
  exact (minimalPeriod_pos_of_mem_periodicPts ha).ne'

/-- An integer power of a permutation fixes `x` exactly when the exponent is a multiple of the
minimal period of `x`. This is `MulAction.zpow_smul_eq_iff_minimalPeriod_dvd` for the action of
permutations by evaluation. -/
theorem zpow_apply_eq_self_iff_minimalPeriod_dvd {α : Type*} (σ : Perm α) (x : α) (n : ℤ) :
    (σ ^ n) x = x ↔ (minimalPeriod σ x : ℤ) ∣ n := by
  have hσ : (fun y : α ↦ σ • y) = ⇑σ := funext fun _ ↦ Perm.smul_def _ _
  rw [← hσ, ← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd, Perm.smul_def]

/-- Two integer powers of a permutation agree at `x` exactly when their exponents differ by a
multiple of the minimal period of `x`. -/
theorem zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd {α : Type*} (σ : Perm α) (x : α)
    (m n : ℤ) : (σ ^ m) x = (σ ^ n) x ↔ (minimalPeriod σ x : ℤ) ∣ m - n := by
  rw [← zpow_apply_eq_self_iff_minimalPeriod_dvd, sub_eq_neg_add, zpow_add, mul_apply, zpow_neg,
    inv_eq_iff_eq]

/-- The iterates of a periodic point `a` below its minimal period are the points on the cycle of
`a`. The type can be infinite. -/
theorem image_iterate_Iio_minimalPeriod {α : Type*} {σ : Perm α} {a : α}
    (ha : a ∈ periodicPts σ) :
    (σ^[·] a) '' Set.Iio (minimalPeriod σ a) = {x | σ.SameCycle a x} := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (finite_setOf_sameCycle_of_mem_periodicPts ha)
  · rintro _ ⟨i, -, rfl⟩
    simpa only [Set.mem_ofPred_eq, iterate_eq_pow] using (SameCycle.refl σ a).pow_right
  · rw [ncard_setOf_sameCycle, iterate_injOn_Iio_minimalPeriod.ncard_image, Set.ncard_Iio_nat]

/-- For a periodic point `a` of a permutation `σ`, the members of the list of the iterates of `a`
below its minimal period are the points on the cycle of `a`. The type can be infinite. -/
theorem mem_map_iterate_range_minimalPeriod_iff {α : Type*} {σ : Perm α} {a x : α}
    (ha : a ∈ periodicPts σ) :
    x ∈ (List.range (minimalPeriod σ a)).map (fun i => (⇑σ)^[i] a) ↔ σ.SameCycle a x := by
  simpa using Set.ext_iff.1 (image_iterate_Iio_minimalPeriod ha) x

/-- The periodic orbit of a periodic point `a` of a permutation `σ` consists of the points on the
cycle of `a`. The type can be infinite. -/
theorem mem_periodicOrbit_iff_sameCycle {α : Type*} {σ : Perm α} {a x : α}
    (ha : a ∈ periodicPts σ) : x ∈ periodicOrbit σ a ↔ σ.SameCycle a x := by
  rw [← mem_map_iterate_range_minimalPeriod_iff ha, periodicOrbit_def, Cycle.mem_coe_iff]

/-- A set mapped into itself by a permutation of a finite type contains the cycle of each of
its elements. -/
theorem SameCycle.mem_of_forall_apply_mem {α : Type*} [Finite α] {σ : Perm α} {a x : α}
    {s : Set α} (hs : ∀ a ∈ s, σ a ∈ s) (h : σ.SameCycle a x) (ha : a ∈ s) : x ∈ s := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  rw [← iterate_eq_pow]
  exact Set.MapsTo.iterate hs i ha

end Equiv.Perm
