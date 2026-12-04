/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import TauCeti.Data.Nat.Interval

/-!
# Sums of `p`-adic valuations over intervals

Double counting powers of `p`, `p ^ i` (`1 ≤ i ≤ a`), over the interval `[1, n)` gives
`(∑ h ∈ Finset.Ico 1 n, (a - padicValNat p h)) + ∑ i ∈ Finset.Icc 1 a, n / p ^ i = a * n`
whenever `0 < n` and `a ≤ padicValNat p n`; here `p : ℕ` need not be prime.

For integer intervals `Finset.Icc a b`, the same double-counting technique yields Legendre-type
upper bounds on `∑ k ∈ Finset.Icc a b, padicValInt p k` (again for arbitrary `p : ℕ` without
requiring primality), together with symmetric-interval specializations and small-interval vanishing
lemmas used to control `p`-adic valuation sums over integer jump windows:

* `TauCeti.sum_Ico_sub_padicValNat_add_sum_Icc_div`: exact double-counting identity on `[1, n)`.
* `TauCeti.multiplicity_le_card_filter_pow_dvd` and `TauCeti.padicValInt_le_card_filter_pow_dvd`:
  for `m ≤ H` (or `k.natAbs ≤ H`), `multiplicity p m` (or `padicValInt p k`) is bounded by the
  count of `i < p.log H` with `p ^ (i + 1) ∣ m` (or `((p ^ (i + 1) : ℕ) : ℤ) ∣ k`).
* `TauCeti.sum_padicValInt_Icc_le_sum_div`: Legendre-type bound
  `∑ k ∈ Finset.Icc a b, padicValInt p k ≤`
  `∑ i ∈ Finset.range (p.log H), ((b - a).toNat / p ^ (i + 1) + 1)`
  whenever every `k ∈ Finset.Icc a b` satisfies `k.natAbs ≤ H`.
* `TauCeti.sum_padicValInt_Icc_le`: if `(b - a).toNat ≤ p * r` and every `k ∈ Finset.Icc a b`
  satisfies `k.natAbs ≤ H`, then `∑ k ∈ Finset.Icc a b, padicValInt p k ≤ 2 * r + p.log H`.
* `TauCeti.sum_padicValInt_Icc_sub_add_le`: symmetric-interval bound `4 * m + p.log H` when
  `n ≤ p * m` and `|c| + n ≤ H`.
* `TauCeti.padicValInt_eq_zero_of_natAbs_lt`, `TauCeti.sum_padicValInt_eq_zero_of_forall_natAbs_lt`,
  and `TauCeti.sum_padicValInt_Icc_sub_add_eq_zero`: vanishing of `padicValInt p k` and its sums
  when all elements have absolute value strictly less than `p`.

## Provenance

The integer-interval upper bounds and small-interval vanishing lemmas are adapted from `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), `grh/src/New/Congruences/Lifting/SidePoints.lean` (`New.Lift.card_filter_dvd_Icc_le`,
`New.Lift.sum_padicValInt_Icc_le`) and `grh/src/New/Congruences/Lifting/CupOrthogonalityBounds.lean`
(`New.Lift.noMultipleNear_of_add_lt`), generalized to arbitrary integer intervals `Finset.Icc a b`,
the explicit divisor-sum form, and arbitrary `p : ℕ` (dropping `p.Prime`).
-/

public section

open Finset

namespace TauCeti

/-- For `0 < n` and `a ≤ v_p(n)` (with `p : ℕ` not necessarily prime),
`(∑_{1 ≤ h < n} (a - v_p(h))) + ∑_{1 ≤ i ≤ a} n / p ^ i = a * n`. -/
theorem sum_Ico_sub_padicValNat_add_sum_Icc_div (p : ℕ) {n a : ℕ} (hn : 0 < n)
    (ha : a ≤ padicValNat p n) :
    (∑ h ∈ Finset.Ico 1 n, (a - padicValNat p h)) +
      ∑ i ∈ Finset.Icc 1 a, n / p ^ i = a * n := by
  rcases eq_or_ne p 1 with rfl | hp1
  · have ha0 : a = 0 := by simpa [Nat.padicValNat_def] using ha
    subst ha0
    simp
  have ha' : a ≤ multiplicity p n := by rwa [← Nat.padicValNat_def]
  have hterm : ∀ h ∈ Finset.Ico 1 n,
      a - padicValNat p h = ∑ i ∈ Finset.Icc 1 a, if ¬ p ^ i ∣ h then 1 else 0 := by
    intro h hh
    rw [Finset.mem_Ico] at hh
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : {i ∈ Finset.Icc 1 a | ¬ p ^ i ∣ h} = Finset.Icc (padicValNat p h + 1) a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.padicValNat_def,
        Nat.pow_dvd_iff_le_multiplicity hp1 (by omega : h ≠ 0)]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, ← Finset.sum_add_distrib]
  have hinner : ∀ i ∈ Finset.Icc 1 a,
      (∑ h ∈ Finset.Ico 1 n, if ¬ p ^ i ∣ h then 1 else 0) + n / p ^ i = n := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hdvd : p ^ i ∣ n := (Nat.pow_dvd_iff_le_multiplicity hp1 hn.ne').mpr (hi.2.trans ha')
    have hdiv : n / p ^ i = (n - 1) / p ^ i + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      exact Nat.succ_div_of_dvd (by rw [Nat.sub_add_cancel hn]; exact hdvd)
    rw [Finset.sum_boole, Nat.cast_id, hdiv, ← add_assoc, Nat.Ico_filter_not_dvd_card_add_div,
      Nat.sub_add_cancel hn]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
    Nat.add_sub_cancel]

private theorem card_Icc_filter_dvd_le (a b : ℤ) (q : ℕ) :
    #{k ∈ Finset.Icc a b | (q : ℤ) ∣ k} ≤ (b - a).toNat / q + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · suffices #{k ∈ Finset.Icc a b | (0 : ℤ) ∣ k} ≤ 1 by simpa using this
    exact Finset.card_le_one.2 fun x hx y hy ↦ by
      have hx0 : x = 0 := zero_dvd_iff.1 (Finset.mem_filter.1 hx).2
      have hy0 : y = 0 := zero_dvd_iff.1 (Finset.mem_filter.1 hy).2
      rw [hx0, hy0]
  by_cases hab : a ≤ b
  · have hq_pos : (0 : ℤ) < q := Int.natCast_pos.2 hq
    have h_card : #(Finset.Icc (0 : ℤ) ((b - a).toNat / q : ℕ)) = (b - a).toNat / q + 1 := by
      rw [Int.card_Icc, sub_zero]
      norm_cast
    rw [← h_card]
    refine Finset.card_le_card_of_injOn (fun k ↦ (k - a) / q) ?_ ?_
    · intro k hk
      obtain ⟨h_lower, h_upper⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
      refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Int.ediv_nonneg (by omega) hq_pos.le, ?_⟩)
      exact_mod_cast Int.ediv_le_ediv hq_pos (by omega : k - a ≤ (b - a).toNat)
    · intro k hk l hl h_eq
      obtain ⟨-, x, rfl⟩ := Finset.mem_filter.1 hk
      obtain ⟨-, y, rfl⟩ := Finset.mem_filter.1 hl
      simp only [sub_eq_neg_add _ a, Int.add_mul_ediv_left _ _ hq_pos.ne', add_right_inj] at h_eq
      rw [h_eq]
  · simp [Finset.Icc_eq_empty hab]

/-- For any `p : ℕ` and natural number `m ≤ H`, `multiplicity p m` is at most the number of
`i < p.log H` such that `p ^ (i + 1) ∣ m`. -/
theorem multiplicity_le_card_filter_pow_dvd {p H m : ℕ} (hm : m ≤ H) :
    multiplicity p m ≤ #{i ∈ Finset.range (p.log H) | p ^ (i + 1) ∣ m} := by
  rcases lt_or_ge p 2 with hp | hp
  · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals simp
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have h_log : multiplicity p m ≤ p.log H :=
    (multiplicity_le_nat_log m).trans (Nat.log_mono_right hm)
  refine (Finset.card_range _).ge.trans
    (Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨?_, ?_⟩)
  · exact Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le h_log)
  · exact pow_dvd_of_le_multiplicity (Finset.mem_range.1 hi)

/-- For any `p : ℕ` and integer `k` with `k.natAbs ≤ H`, `padicValInt p k` is at most the number of
`i < p.log H` such that `p ^ (i + 1) ∣ k`. -/
theorem padicValInt_le_card_filter_pow_dvd {p H : ℕ} {k : ℤ} (hk : k.natAbs ≤ H) :
    padicValInt p k ≤ #{i ∈ Finset.range (p.log H) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} := by
  simpa only [padicValInt, Int.natCast_dvd] using multiplicity_le_card_filter_pow_dvd (p := p) hk

/-- Legendre-type upper bound for the sum of `padicValInt p k` over an integer interval
`Finset.Icc a b` whose elements have absolute value at most `H`. -/
theorem sum_padicValInt_Icc_le_sum_div {p H : ℕ} {a b : ℤ}
    (hH : ∀ k ∈ Finset.Icc a b, k.natAbs ≤ H) :
    ∑ k ∈ Finset.Icc a b, padicValInt p k ≤
      ∑ i ∈ Finset.range (p.log H), ((b - a).toNat / p ^ (i + 1) + 1) := by
  calc
    ∑ k ∈ Finset.Icc a b, padicValInt p k
      ≤ ∑ k ∈ Finset.Icc a b, #{i ∈ Finset.range (p.log H) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} :=
        Finset.sum_le_sum fun k hk ↦ padicValInt_le_card_filter_pow_dvd (hH k hk)
    _ = ∑ i ∈ Finset.range (p.log H),
          #{k ∈ Finset.Icc a b | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} := by
        simpa only [Finset.card_filter] using Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range (p.log H), ((b - a).toNat / p ^ (i + 1) + 1) :=
        Finset.sum_le_sum fun i _ ↦ card_Icc_filter_dvd_le a b (p ^ (i + 1))

/-- For any `p : ℕ` and an interval `Finset.Icc a b` of length `(b - a).toNat ≤ p * r` whose
elements have absolute value at most `H`, the sum of `padicValInt p k` over `Finset.Icc a b` is at
most `2 * r + p.log H`. -/
theorem sum_padicValInt_Icc_le {p r H : ℕ} {a b : ℤ} (hlen : (b - a).toNat ≤ p * r)
    (hH : ∀ k ∈ Finset.Icc a b, k.natAbs ≤ H) :
    ∑ k ∈ Finset.Icc a b, padicValInt p k ≤ 2 * r + p.log H := by
  rcases lt_or_ge p 2 with hp | hp
  · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals simp [padicValInt]
  have h_div (i : ℕ) : (b - a).toNat / p ^ (i + 1) ≤ r / p ^ i := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (Nat.div_le_of_le_mul hlen)
  have h_geom : ∑ i ∈ Finset.range (p.log H), r / p ^ i ≤ 2 * r := by
    have hp_le : p ≤ 2 * (p - 1) := by omega
    refine (Nat.geom_sum_le hp _ _).trans (Nat.div_le_of_le_mul ?_)
    linarith [Nat.mul_le_mul_left r hp_le]
  calc
    ∑ k ∈ Finset.Icc a b, padicValInt p k
      ≤ ∑ i ∈ Finset.range (p.log H), ((b - a).toNat / p ^ (i + 1) + 1) :=
        sum_padicValInt_Icc_le_sum_div hH
    _ ≤ ∑ i ∈ Finset.range (p.log H), (r / p ^ i + 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right (h_div i) 1
    _ ≤ 2 * r + p.log H := by
        simpa [Finset.sum_add_distrib] using h_geom

/-- Symmetric-interval bound: if `n ≤ p * m` and `|c| + n ≤ H`, then the sum of `padicValInt p k`
over `Finset.Icc (c - n) (c + n)` is at most `4 * m + p.log H`. -/
theorem sum_padicValInt_Icc_sub_add_le {n p m H : ℕ} {c : ℤ} (hn : n ≤ p * m)
    (hH : |c| + n ≤ H) :
    ∑ k ∈ Finset.Icc (c - n) (c + n), padicValInt p k ≤ 4 * m + p.log H := by
  have hlen : (c + n - (c - n)).toNat ≤ p * (2 * m) := by
    have : (c + n - (c - n)).toNat = 2 * n := by omega
    rw [this]
    linarith
  have hbound : ∀ k ∈ Finset.Icc (c - n) (c + n), k.natAbs ≤ H := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hk
    have hc := abs_le.1 (le_refl |c|)
    omega
  have h := sum_padicValInt_Icc_le (p := p) hlen hbound
  omega

/-- If `k.natAbs < p`, then `padicValInt p k = 0`. -/
theorem padicValInt_eq_zero_of_natAbs_lt {p : ℕ} {k : ℤ} (hk : k.natAbs < p) :
    padicValInt p k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact padicValInt.eq_zero_of_not_dvd fun hdvd ↦
      hk0 (Int.eq_zero_of_abs_lt_dvd hdvd (by rwa [← Int.natCast_natAbs, Nat.cast_lt]))

/-- If every `k ∈ s` satisfies `k.natAbs < p`, then `∑ k ∈ s, padicValInt p k = 0`. -/
theorem sum_padicValInt_eq_zero_of_forall_natAbs_lt {p : ℕ} {s : Finset ℤ}
    (hs : ∀ k ∈ s, k.natAbs < p) :
    ∑ k ∈ s, padicValInt p k = 0 :=
  Finset.sum_eq_zero fun k hk ↦ padicValInt_eq_zero_of_natAbs_lt (hs k hk)

/-- If `|c| + n < p`, then `∑ k ∈ Finset.Icc (c - n) (c + n), padicValInt p k = 0`. -/
theorem sum_padicValInt_Icc_sub_add_eq_zero {n p : ℕ} {c : ℤ} (hlt : |c| + n < p) :
    ∑ k ∈ Finset.Icc (c - n) (c + n), padicValInt p k = 0 := by
  refine sum_padicValInt_eq_zero_of_forall_natAbs_lt fun k hk ↦ ?_
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hk
  have hc := abs_le.1 (le_refl |c|)
  omega

end TauCeti
