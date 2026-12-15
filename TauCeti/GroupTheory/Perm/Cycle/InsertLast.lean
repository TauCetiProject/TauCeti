/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import TauCeti.GroupTheory.Perm.ComputedCycleType
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cycles of a permutation with a last point inserted

A permutation `τ` of `Fin (n + 1)` restricts to a permutation `σ` of `Fin n` by deleting the last
point `Fin.last n` from its cycle. Either that point is fixed by `τ`, so that
`τ i.castSucc = (σ i).castSucc` for all `i`, or it sits in the cycle of `σ` just before some `k`,
so that `τ (Fin.last n) = k.castSucc` and `τ i.castSucc` is `Fin.last n` when `σ i = k` and
`(σ i).castSucc` otherwise. This file compares the orbits, minimal periods, cycles and cycle
minima of `τ` and `σ` in both cases.

## Main declarations

* `Equiv.Perm.exists_minimalPeriod_eq_succ`,
  `Equiv.Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod`: under a permutation of a finite
  type every point has positive minimal period, and does not return to itself before it.
* `Equiv.Perm.pow_apply_castSucc_of_forall`, `Equiv.Perm.minimalPeriod_castSucc_of_forall`,
  `Equiv.Perm.sameCycle_castSucc_iff_of_forall`: if `τ` follows `σ` along the orbit of `i`, the
  orbit, minimal period and cycle of `i.castSucc` under `τ` are those of `i` under `σ`.
* `Equiv.Perm.pow_succ_apply_last_of_insert`, `Equiv.Perm.minimalPeriod_last_of_insert`,
  `Equiv.Perm.sameCycle_last_castSucc_iff_of_insert`: if the last point is inserted just before
  `k`, its orbit runs through the orbit of `k`, and its cycle is that of `k` with one more point.
* `Equiv.Perm.sameCycle_castSucc_castSucc_iff_of_insert`,
  `Equiv.Perm.filter_isCycleMin_of_insert`, `Equiv.Perm.filter_isCycleMin_of_fix`: the points of
  `Fin n` lie in the same cycle of `τ` exactly when they do for `σ`, and the cycle minima of `τ`
  are those of `σ`, together with the last point when it is fixed.
-/

public section

open Equiv Function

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

variable {n : ℕ} {σ : Perm (Fin n)} {τ : Perm (Fin (n + 1))} {k : Fin n}

/-! ### Following `σ` along an orbit -/

/-- If `τ` follows `σ` along the orbit of `i`, read through `Fin.castSucc`, then so do its
powers. -/
theorem pow_apply_castSucc_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) (j : ℕ) :
    (τ ^ j) i.castSucc = ((σ ^ j) i).castSucc := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply, ih, h]

/-- If `τ` follows `σ` along the orbit of `i`, then `i.castSucc` has the same minimal period under
`τ` as `i` under `σ`. -/
theorem minimalPeriod_castSucc_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) :
    minimalPeriod τ i.castSucc = minimalPeriod σ i :=
  minimalPeriod_eq_minimalPeriod_iff.mpr fun j ↦ by
    simp only [IsPeriodicPt, IsFixedPt, iterate_eq_pow, pow_apply_castSucc_of_forall h,
      Fin.castSucc_inj]

/-- If `τ` follows `σ` along the orbit of `i`, then the cycle of `i.castSucc` under `τ` is the
image of the orbit of `i` under `σ`. -/
theorem sameCycle_castSucc_iff_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc)
    (u : Fin (n + 1)) : τ.SameCycle i.castSucc u ↔ ∃ j : ℕ, ((σ ^ j) i).castSucc = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨j, by simp [pow_apply_castSucc_of_forall h, hj]⟩⟩
  obtain ⟨j, hj⟩ := hu.exists_nat_pow_eq
  exact ⟨j, by rw [← hj, pow_apply_castSucc_of_forall h]⟩

/-- If `τ` follows `σ` along the orbit of `i`, then `i.castSucc` and `j.castSucc` lie in the same
cycle of `τ` exactly when `i` and `j` lie in the same cycle of `σ`. -/
theorem sameCycle_castSucc_castSucc_iff_of_forall {i : Fin n}
    (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) (j : Fin n) :
    τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j := by
  rw [sameCycle_castSucc_iff_of_forall h]
  simp only [Fin.castSucc_inj]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by simp [hm]⟩, fun h ↦ h.exists_nat_pow_eq⟩

/-- If `τ` agrees with `σ` on `Fin n`, read through `Fin.castSucc`, then `τ` follows `σ` along
every orbit. -/
theorem apply_castSucc_pow_apply_of_fix (hc : ∀ i, τ i.castSucc = (σ i).castSucc) (i : Fin n)
    (j : ℕ) : τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc := by
  rw [hc, pow_succ', mul_apply]

/-! ### Inserting the last point just before `k` -/

/-- If the last point is inserted just before `k`, then `τ` follows `σ` along every orbit that
does not contain `k`. -/
theorem apply_castSucc_pow_apply_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    {i : Fin n} (hi : ¬ σ.SameCycle k i) (j : ℕ) :
    τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc := by
  rw [hc, ite_eq_right fun h ↦ hi (SameCycle.symm ⟨((j + 1 : ℕ) : ℤ), by
    rw [zpow_natCast, pow_succ', mul_apply, h]⟩), pow_succ', mul_apply]

/-- If the last point is inserted just before `k`, then before returning, the orbit of the last
point under `τ` runs through the orbit of `k` under `σ`. -/
theorem pow_succ_apply_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) {j : ℕ} (hj : j < minimalPeriod σ k) :
    (τ ^ (j + 1)) (Fin.last n) = ((σ ^ j) k).castSucc := by
  induction j with
  | zero => simp [hl]
  | succ j ih =>
    rw [pow_succ', mul_apply, ih (by omega), hc, ← mul_apply, ← pow_succ',
      ite_eq_right (pow_apply_ne_self_of_pos_of_lt_minimalPeriod j.succ_ne_zero hj)]

/-- If the last point is inserted just before `k`, it returns to itself after one more step than
`k` does under `σ`. -/
theorem pow_minimalPeriod_add_one_apply_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    (τ ^ (minimalPeriod σ k + 1)) (Fin.last n) = Fin.last n := by
  obtain ⟨p, hp⟩ := σ.exists_minimalPeriod_eq_succ k
  have h : (σ ^ (p + 1)) k = k := by
    rw [← hp, ← iterate_eq_pow]
    exact isPeriodicPt_minimalPeriod σ k
  rw [hp, pow_succ', mul_apply, pow_succ_apply_last_of_insert hc hl (by omega), hc,
    ← mul_apply, ← pow_succ', h]
  simp

/-- If the last point is inserted just before `k`, its minimal period under `τ` is one more than
that of `k` under `σ`. -/
theorem minimalPeriod_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    minimalPeriod τ (Fin.last n) = minimalPeriod σ k + 1 := by
  have hper : IsPeriodicPt τ (minimalPeriod σ k + 1) (Fin.last n) := by
    rw [IsPeriodicPt, IsFixedPt, iterate_eq_pow]
    exact pow_minimalPeriod_add_one_apply_last_of_insert hc hl
  refine le_antisymm (hper.minimalPeriod_le (Nat.succ_pos _)) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := τ.exists_minimalPeriod_eq_succ (Fin.last n)
  have h := isPeriodicPt_minimalPeriod τ (Fin.last n)
  rw [hj, IsPeriodicPt, IsFixedPt, iterate_eq_pow,
    pow_succ_apply_last_of_insert hc hl (by omega)] at h
  exact Fin.castSucc_ne_last _ h

/-- If the last point is inserted just before `k`, it lies in the same cycle of `τ` as
`i.castSucc` exactly when `k` and `i` lie in the same cycle of `σ`. -/
theorem sameCycle_last_castSucc_iff_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) (i : Fin n) :
    τ.SameCycle (Fin.last n) i.castSucc ↔ σ.SameCycle k i := by
  have hp := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts k)
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    have hm' : (τ ^ (m % (minimalPeriod σ k + 1))) (Fin.last n) = i.castSucc := by
      rw [← minimalPeriod_last_of_insert hc hl, ← iterate_eq_pow,
        iterate_mod_minimalPeriod_eq, iterate_eq_pow, hm]
    obtain ⟨j, hj⟩ : ∃ j, m % (minimalPeriod σ k + 1) = j + 1 := by
      refine Nat.exists_eq_add_one_of_ne_zero fun h0 ↦ ?_
      rw [h0, pow_zero, one_apply] at hm'
      exact Fin.castSucc_ne_last i hm'.symm
    have hjlt : j < minimalPeriod σ k := by
      have := Nat.mod_lt m (Nat.succ_pos (minimalPeriod σ k))
      rw [hj] at this
      omega
    rw [hj, pow_succ_apply_last_of_insert hc hl hjlt, Fin.castSucc_inj] at hm'
    exact ⟨j, by simpa using hm'⟩
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    refine ⟨((m % minimalPeriod σ k + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ_apply_last_of_insert hc hl (Nat.mod_lt _ hp),
      ← iterate_eq_pow, iterate_mod_minimalPeriod_eq, iterate_eq_pow, hm]

/-- If the last point is inserted just before `k`, then `i.castSucc` and `j.castSucc` lie in the
same cycle of `τ` exactly when `i` and `j` lie in the same cycle of `σ`. -/
theorem sameCycle_castSucc_castSucc_iff_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) (i j : Fin n) :
    τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j := by
  by_cases hki : σ.SameCycle k i
  · have h := (sameCycle_last_castSucc_iff_of_insert hc hl i).mpr hki
    refine Iff.trans ⟨fun hij ↦ h.trans hij, fun hj ↦ h.symm.trans hj⟩ ?_
    rw [sameCycle_last_castSucc_iff_of_insert hc hl j]
    exact ⟨fun hj ↦ hki.symm.trans hj, fun hij ↦ hki.trans hij⟩
  · exact sameCycle_castSucc_castSucc_iff_of_forall
      (apply_castSucc_pow_apply_of_insert hc hki) j

/-! ### Cycle minima -/

/-- If `τ` and `σ` have the same cycles on `Fin n`, read through `Fin.castSucc`, then `i.castSucc`
is a cycle minimum of `τ` exactly when `i` is a cycle minimum of `σ`. -/
theorem isCycleMin_castSucc_iff
    (h : ∀ i j : Fin n, τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j) (i : Fin n) :
    τ.IsCycleMin i.castSucc ↔ σ.IsCycleMin i := by
  refine ⟨fun hi j hij ↦ ?_, fun hi u hu ↦ ?_⟩
  · exact Fin.castSucc_le_castSucc_iff.mp (hi _ ((h i j).mpr hij))
  · induction u using Fin.lastCases with
    | last => exact (Fin.castSucc_lt_last i).le
    | cast j => exact Fin.castSucc_le_castSucc_iff.mpr (hi j ((h i j).mp hu))

/-- If the last point is inserted just before `k`, the cycle minima of `τ` are those of `σ`. -/
theorem filter_isCycleMin_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    Finset.univ.filter τ.IsCycleMin =
      (Finset.univ.filter σ.IsCycleMin).map Fin.castSuccEmb := by
  ext u
  induction u using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
    exact fun h ↦ (Fin.castSucc_lt_last k).not_ge (h _ ⟨1, by simp [hl]⟩)
  | cast i =>
    simp [isCycleMin_castSucc_iff (sameCycle_castSucc_castSucc_iff_of_insert hc hl)]

/-- If `τ` fixes the last point and agrees with `σ` elsewhere, the cycle minima of `τ` are those
of `σ` together with the last point. -/
theorem filter_isCycleMin_of_fix
    (hc : ∀ i, τ i.castSucc = (σ i).castSucc) (hl : τ (Fin.last n) = Fin.last n) :
    Finset.univ.filter τ.IsCycleMin =
      insert (Fin.last n) ((Finset.univ.filter σ.IsCycleMin).map Fin.castSuccEmb) := by
  ext u
  induction u using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
      iff_true]
    intro u hu
    rw [← hu.eq_of_left hl]
  | cast i =>
    simp [isCycleMin_castSucc_iff fun i j ↦
      sameCycle_castSucc_castSucc_iff_of_forall (apply_castSucc_pow_apply_of_fix hc i) j,
      (Fin.castSucc_ne_last i)]

end Equiv.Perm
