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
* `Equiv.Perm.exists_nodup_flatten_forall_mem_iff_sameCycle`: a set mapped into itself by a
  permutation of a finite type is enumerated without repetitions by a list of lists, one for
  each cycle meeting it. This turns a statement about the cycles of `σ` in the set into one
  about an ordered partition of the set, as needed for ordered products in a noncommutative
  group.
* `Equiv.Perm.exists_minimalPeriod_eq_succ`,
  `Equiv.Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod`: under a permutation of a finite
  type every point has positive minimal period, and does not return to itself before it.
* `Equiv.Perm.minimalPeriod_symm`, `Equiv.Perm.mem_periodicPts_symm`: a permutation and its
  inverse have the same minimal periods and the same periodic points.
* `Equiv.Perm.zpow_apply_eq_self_iff_minimalPeriod_dvd`,
  `Equiv.Perm.zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd`: two integer powers of a
  permutation agree at a point exactly when their exponents are congruent modulo its minimal
  period. Hence an agreement passes to a point of another permutation whose minimal period
  divides it (`Equiv.Perm.zpow_apply_eq_zpow_apply_of_minimalPeriod_dvd`).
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

/-- A permutation and its inverse have the same periodic points. -/
@[simp]
theorem mem_periodicPts_symm {α : Type*} {σ : Perm α} {i : α} :
    i ∈ periodicPts σ.symm ↔ i ∈ periodicPts σ := by
  simp only [← minimalPeriod_pos_iff_mem_periodicPts, minimalPeriod_symm]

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

/-- If the minimal period of `b` under `τ` divides that of `a` under `σ`, then two integer powers of
`τ` agree at `b` as soon as the same powers of `σ` agree at `a`. -/
theorem zpow_apply_eq_zpow_apply_of_minimalPeriod_dvd {α β : Type*} {σ : Perm α} {τ : Perm β}
    {a : α} {b : β} (h : minimalPeriod τ b ∣ minimalPeriod σ a) {m n : ℤ}
    (hσ : (σ ^ m) a = (σ ^ n) a) : (τ ^ m) b = (τ ^ n) b := by
  rw [zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd] at hσ ⊢
  exact (Int.natCast_dvd_natCast.mpr h).trans hσ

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

/-- **Enumeration of the cycles meeting a stable set.** Let `σ` be a permutation of a finite type
and `s` a set mapped into itself by `σ`. There is a list of lists `L` whose concatenation
enumerates the elements of `s` without repetitions and each of whose members enumerates the cycle
of `σ` through one of its elements. -/
theorem exists_nodup_flatten_forall_mem_iff_sameCycle {α : Type*} [Finite α] (σ : Perm α)
    {s : Set α} (hs : ∀ a ∈ s, σ a ∈ s) :
    ∃ L : List (List α), L.flatten.Nodup ∧ (∀ a, a ∈ L.flatten ↔ a ∈ s) ∧
      ∀ l ∈ L, ∃ a ∈ s, ∀ b, b ∈ l ↔ σ.SameCycle a b := by
  classical
  cases nonempty_fintype α
  -- One block for each class of the cycle relation that meets `s`.
  let q : α → Quotient (SameCycle.setoid σ) := Quotient.mk _
  let blk : Quotient (SameCycle.setoid σ) → List α := fun c =>
    (Finset.univ.filter fun b => q b = c).toList
  have hblk (c : Quotient (SameCycle.setoid σ)) (b : α) : b ∈ blk c ↔ q b = c := by
    simp [blk]
  have hq (a b : α) : q a = q b ↔ σ.SameCycle a b := Quotient.eq
  -- A cycle through an element of `s` lies in `s`.
  have hpow {a : α} (ha : a ∈ s) (i : ℕ) : (σ ^ i) a ∈ s := by
    induction i with
    | zero => simpa using ha
    | succ i ih => simpa [pow_succ'] using hs _ ih
  have hmem {a b : α} (h : σ.SameCycle a b) (ha : a ∈ s) : b ∈ s := by
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact hpow ha i
  refine ⟨((Finset.univ.filter (· ∈ s)).image q).toList.map blk, ?_, fun a => ?_, fun l hl => ?_⟩
  · refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hl
      exact Finset.nodup_toList _
    · refine List.pairwise_map.mpr ((Finset.nodup_toList _).imp fun {c d} hcd => ?_)
      exact List.disjoint_left.mpr fun b hb hb' =>
        hcd (((hblk c b).mp hb).symm.trans ((hblk d b).mp hb'))
  · simp only [List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, ha⟩
      exact hmem ((hq b a).mp ((hblk _ a).mp ha).symm) hb
    · exact fun ha => ⟨blk (q a), ⟨q a, ⟨a, ha, rfl⟩, rfl⟩, (hblk _ a).mpr rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hc)
    exact ⟨a, (Finset.mem_filter.mp ha).2, fun b => by rw [hblk, eq_comm, hq]⟩

end Equiv.Perm
