/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Int.Progression

/-!
# Counting a periodic predicate on an interval

A predicate `p` on `ℕ` of period `a` holds on `a.count p` of the naturals in every block of `a`
consecutive naturals (`Nat.filter_Ico_card_eq_of_periodic`). Splitting an interval into whole
blocks, an interval of length `M` contains between `⌊M / a⌋ · a.count p` and
`(⌊M / a⌋ + 1) · a.count p` naturals satisfying `p`. Hence the number of naturals in `[n, n + ⌊x⌋)`,
or in `(n, n + ⌊x⌋]`, satisfying `p` is `x · a.count p / a` up to an error of at most
`a.count p`, for `x ≥ 0` in any ordered field with a floor.

In a sieve, `p` is a set of residue classes modulo a squarefree `d`, and this error bound is the
remainder of the sieve that counts the integers of an interval in those classes.

## Main results

* `Function.Periodic.card_filter_Ico_add_mul_eq`: `q` whole periods contain `q · a.count p`
  naturals satisfying `p`.
* `Function.Periodic.div_mul_count_le_card_filter_Ico`,
  `Function.Periodic.card_filter_Ico_le_div_add_one_mul_count`: the two bounds on an interval of
  length `M`.
* `Function.Periodic.abs_card_filter_Ico_floor_sub_le_count`: the count on `[n, n + ⌊x⌋)`
  differs from `x · a.count p / a` by at most `a.count p`;
  `Function.Periodic.abs_card_filter_Ioc_floor_sub_le_count` is the same bound on
  `(n, n + ⌊x⌋]`.
* `Nat.abs_card_range_filter_mul_succ_modEq_sub_div_le_one`: the bound for a single residue
  class along a progression whose step is coprime to the modulus.
-/

public section

open Finset

namespace Function.Periodic

variable {p : ℕ → Prop} [DecidablePred p] {a : ℕ}

/-- **Whole periods.** For a predicate of period `a`, the `q` consecutive blocks of length `a`
starting at `n` contain `q · a.count p` naturals satisfying it. -/
theorem card_filter_Ico_add_mul_eq (pp : Function.Periodic p a) (n q : ℕ) :
    #{k ∈ Ico n (n + q * a) | p k} = q * a.count p := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    rw [show n + (q + 1) * a = n + a + q * a by ring,
      ← Ico_union_Ico_eq_Ico (Nat.le_add_right n a) (Nat.le_add_right _ _), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      Nat.filter_Ico_card_eq_of_periodic n a p pp, ih]
    ring

/-- **Lower bound by whole periods.** An interval of length `M` contains at least
`⌊M / a⌋ · a.count p` naturals satisfying a predicate of period `a`. -/
theorem div_mul_count_le_card_filter_Ico (pp : Function.Periodic p a) (n M : ℕ) :
    M / a * a.count p ≤ #{k ∈ Ico n (n + M) | p k} := by
  rw [← pp.card_filter_Ico_add_mul_eq]
  exact card_le_card (filter_subset_filter _
    (Ico_subset_Ico_right (Nat.add_le_add_left (Nat.div_mul_le_self M a) n)))

/-- **Upper bound by whole periods.** For a positive period `a`, an interval of length `M`
contains at most `(⌊M / a⌋ + 1) · a.count p` naturals satisfying a predicate of period `a`. -/
theorem card_filter_Ico_le_div_add_one_mul_count (pp : Function.Periodic p a)
    (ha : 0 < a) (n M : ℕ) :
    #{k ∈ Ico n (n + M) | p k} ≤ (M / a + 1) * a.count p := by
  rw [← pp.card_filter_Ico_add_mul_eq]
  refine card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (Nat.add_le_add_left ?_ n)))
  rw [add_one_mul]
  exact (Nat.lt_div_mul_add ha).le

section Floor

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- **Frequency of a periodic predicate.** For a predicate of positive period `a` and `x ≥ 0` in
an ordered field with a floor, the number of naturals in `[n, n + ⌊x⌋)` satisfying it differs from
`x · a.count p / a` by at most `a.count p`. -/
theorem abs_card_filter_Ico_floor_sub_le_count (pp : Function.Periodic p a)
    (ha : 0 < a) (n : ℕ) {x : K} (hx : 0 ≤ x) :
    |(#{k ∈ Ico n (n + ⌊x⌋₊) | p k} : K) - x * a.count p / a| ≤ a.count p := by
  set M := ⌊x⌋₊
  set q := M / a
  have hlo' : (q : K) * a.count p ≤ #{k ∈ Ico n (n + M) | p k} := by
    exact_mod_cast pp.div_mul_count_le_card_filter_Ico n M
  have hhi' : (#{k ∈ Ico n (n + M) | p k} : K) ≤ (q + 1) * a.count p := by
    exact_mod_cast pp.card_filter_Ico_le_div_add_one_mul_count ha n M
  -- `q a ≤ M ≤ x < M + 1 ≤ (q + 1) a`, so `x · a.count p / a` also lies between the bounds.
  have ha' : (0 : K) < a := by exact_mod_cast ha
  have hqa : (q : K) * a ≤ x := by
    have h : ((q * a : ℕ) : K) ≤ M := by exact_mod_cast Nat.div_mul_le_self M a
    push_cast at h
    exact h.trans (Nat.floor_le hx)
  have hxa : x ≤ (q + 1) * a := by
    have h : M + 1 ≤ (q + 1) * a := by rw [add_one_mul]; exact Nat.lt_div_mul_add ha
    have h' : ((M + 1 : ℕ) : K) ≤ ((q + 1) * a : ℕ) := by exact_mod_cast h
    push_cast at h'
    linarith [Nat.lt_floor_add_one x]
  have hmid_lo : (q : K) * a.count p ≤ x * a.count p / a := by
    rw [le_div_iff₀ ha']
    nlinarith
  have hmid_hi : x * a.count p / a ≤ (q + 1) * a.count p := by
    rw [div_le_iff₀ ha']
    nlinarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Frequency of a periodic predicate on `(n, n + ⌊x⌋]`.** For a predicate of positive period
`a` and `x ≥ 0` in an ordered field with a floor, the number of naturals in `(n, n + ⌊x⌋]`, in
particular in `(0, x]`, satisfying it differs from `x · a.count p / a` by at most `a.count p`. -/
theorem abs_card_filter_Ioc_floor_sub_le_count (pp : Function.Periodic p a)
    (ha : 0 < a) (n : ℕ) {x : K} (hx : 0 ≤ x) :
    |(#{k ∈ Ioc n (n + ⌊x⌋₊) | p k} : K) - x * a.count p / a| ≤ a.count p := by
  have hIoc : Ioc n (n + ⌊x⌋₊) = Ico (n + 1) (n + 1 + ⌊x⌋₊) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hIoc]
  exact pp.abs_card_filter_Ico_floor_sub_le_count ha (n + 1) hx

end Floor

end Function.Periodic

namespace Nat

/-- The number of indices `k < ⌊Y⌋₊` for which `u * (k + 1) ≡ a` modulo `q` differs
from `Y / q` by at most one when `u` is coprime to `q`. -/
theorem abs_card_range_filter_mul_succ_modEq_sub_div_le_one {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {q : ℕ} (a : ℕ) {u : ℕ} (hu : u.Coprime q) {Y : K} (hY : 0 ≤ Y) :
    |(#{k ∈ range ⌊Y⌋₊ | u * (k + 1) ≡ a [MOD q]} : K) - Y / q| ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hu' : u = 1 := by simpa [Nat.Coprime] using hu
    have hcard : #{k ∈ range ⌊Y⌋₊ | u * (k + 1) ≡ a [MOD 0]} ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro k hk l hl
      simp only [mem_filter, hu', one_mul, Nat.modEq_zero_iff] at hk hl
      exact Nat.add_right_cancel (hk.2.trans hl.2.symm)
    rw [Nat.cast_zero, div_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hcard
  have hgcd : (u : ℤ).gcd q = 1 := by simpa using hu
  obtain ⟨b, _, hb⟩ := Int.exists_dvd_progressionTerm_iff_modEq ((u : ℤ) - a) hq hgcd
  have hcong (k : ℕ) : u * (k + 1) ≡ a [MOD q] ↔ k ≡ b [MOD q] := by
    rw [← hb k, ← Int.natCast_modEq_iff, Int.modEq_comm, Int.modEq_iff_dvd]
    have he : ((u : ℤ) - a).progressionTerm u k = (u : ℤ) * (k + 1) - a := by
      rw [Int.progressionTerm_def]
      ring
    push_cast
    rw [he]
  have hperiod : q.count (· ≡ b [MOD q]) = 1 := by
    rw [Nat.count_modEq_card q hq b, Nat.div_self hq, Nat.mod_self]
    simp
  have hp : Function.Periodic (fun k : ℕ ↦ k ≡ b [MOD q]) q :=
    (Nat.periodic_mod q).comp (· = b % q)
  simpa only [hcong, zero_add, Nat.Ico_zero_eq_range, hperiod, Nat.cast_one, mul_one] using
    hp.abs_card_filter_Ico_floor_sub_le_count hq 0 hY

end Nat
