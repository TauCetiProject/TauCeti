/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting values and occurrences of periodic sequences

If a sequence with positive period `a` takes `a` distinct values, its values distinguish
residues modulo `a` (`Function.Periodic.eq_iff_modEq_of_ncard_range_eq`).

A predicate `p` on `ℕ` of period `a` holds on `a.count p` of the naturals in every block of `a`
consecutive naturals (`Nat.filter_Ico_card_eq_of_periodic`). Splitting an interval into whole
blocks, an interval of length `M` contains between `⌊M / a⌋ · a.count p` and
`(⌊M / a⌋ + 1) · a.count p` naturals satisfying `p`. Hence the number of naturals in `[n, n + ⌊x⌋)`,
or in `(n, n + ⌊x⌋]`, satisfying `p` is `x · a.count p / a` up to an error of at most
`a.count p`, for `x ≥ 0` in any ordered field with a floor.

In a sieve, `p` is a set of residue classes modulo a squarefree `d`, and this error bound is the
remainder of the sieve that counts the integers of an interval in those classes.

## Main results

* `Function.Periodic.abs_count_sub_mul_le_mod`: on an initial segment of length `M`, the
  error in the count predicted by one period is at most `M % a`.
* `Function.Periodic.card_filter_Ico_add_mul_eq`: `q` whole periods contain `q · a.count p`
  naturals satisfying `p`.
* `Function.Periodic.div_mul_count_le_card_filter_Ico`,
  `Function.Periodic.card_filter_Ico_le_div_add_one_mul_count`: the two bounds on an interval of
  length `M`.
* `Function.Periodic.abs_card_filter_Ico_floor_sub_le_count`: the count on `[n, n + ⌊x⌋)`
  differs from `x · a.count p / a` by at most `a.count p`;
  `Function.Periodic.abs_card_filter_Ioc_floor_sub_le_count` is the same bound on
  `(n, n + ⌊x⌋]`.
* `Nat.abs_card_filter_coprime_Ioc_floor_sub_le`: the naturals in `(0, x]` coprime to `q > 0`
  number `x · φ(q) / q` up to an error of at most `φ(q)`.
-/

public section

open Finset

namespace Function.Periodic

/-- A sequence of positive period `a` taking `a` distinct values agrees at two indices
exactly when they are congruent modulo `a`. -/
theorem eq_iff_modEq_of_ncard_range_eq {β : Type*} {f : ℕ → β} {a : ℕ}
    (hf : Periodic f a) (ha : 0 < a) (hc : (Set.range f).ncard = a) (i j : ℕ) :
    f i = f j ↔ i ≡ j [MOD a] := by
  have hr : f '' Set.Iio a = Set.range f := by
    refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k % a, Nat.mod_lt k ha, hf.map_mod_nat k⟩
  have hinj : Set.InjOn f (Set.Iio a) := by
    refine Set.injOn_of_ncard_image_eq ?_ (Set.finite_Iio _)
    rw [hr, hc, Set.ncard_Iio_nat]
  rw [← hf.map_mod_nat i, ← hf.map_mod_nat j, Nat.ModEq]
  exact hinj.eq_iff (Nat.mod_lt i ha) (Nat.mod_lt j ha)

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

/-- The count below `m` differs from the prediction using one period by at most the
length of the incomplete period. For period zero this reduces to `Nat.count_le`. -/
theorem abs_count_sub_mul_le_mod {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (pp : Periodic p a) (m : ℕ) :
    |(m.count p : K) - m * (a.count p / (a : K))| ≤ (m % a : ℕ) := by
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · simpa using (Nat.cast_le (α := K)).mpr (Nat.count_le (n := m) p)
  let d := (a.count p : K) / a
  have ha' : (0 : K) < a := by exact_mod_cast ha
  have hd : (a : K) * d = a.count p := mul_div_cancel₀ _ ha'.ne'
  have hd₀ : 0 ≤ d := by unfold d; positivity
  have hd₁ : d ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.count_le p) ha'.le
  -- Subtracting the predicted count makes the error periodic.
  have herr : Periodic (fun n : ℕ ↦ (n.count p : K) - n * d) a := by
    intro n
    dsimp only
    rw [Nat.count_add']
    simp only [pp _, Nat.cast_add, add_mul, hd]
    ring
  rw [← herr.map_mod_nat m, abs_sub_le_iff]
  have hle : ((m % a).count p : K) ≤ (m % a : ℕ) := by exact_mod_cast Nat.count_le p
  exact ⟨(sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd₀)).trans hle,
    (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right (by positivity) hd₁)⟩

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

/-- **Integers coprime to `q` in an interval.** For `q > 0` and `x ≥ 0` in an ordered field with a
floor, the number of naturals in `(0, x]` coprime to `q` differs from `x · φ(q) / q` by at most
`φ(q)`. -/
theorem Nat.abs_card_filter_coprime_Ioc_floor_sub_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] {q : ℕ} (hq : 0 < q) {x : K} (hx : 0 ≤ x) :
    |(#{k ∈ Ioc 0 ⌊x⌋₊ | q.Coprime k} : K) - x * q.totient / q| ≤ q.totient := by
  simpa [Nat.count_eq_card_filter_range, ← Nat.totient_eq_card_coprime] using
    (Nat.periodic_coprime q).abs_card_filter_Ioc_floor_sub_le_count hq 0 hx
