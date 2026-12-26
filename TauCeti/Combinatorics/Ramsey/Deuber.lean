/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.MPCSet
public import TauCeti.Combinatorics.VanDerWaerden

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deuber's theorem for `(m, p, c)`-sets

Deuber's theorem says that for `c ≥ 1` every colouring of the positive integers with finitely
many colours has a monochromatic `(m, p, c)`-set. This file proves it in finite form, with a bound,
and derives Brauer's theorem.

A length `n` is a row-monochromatic `(m, p, c)` bound for colours `κ`
(`TauCeti.IsMPCRowMonoBound m p c κ n`) if every colouring `χ : ℕ → κ` has generators
`x : Fin m → ℤ` such that the `(m, p, c)`-set `mpcSet p c x` lies in `[1, n]` and `χ` is constant
on each row (an integer `z` gets the colour `χ z.toNat`). The number
`TauCeti.mpcRowMonoNumber m p c κ` is the infimum of these lengths. An `(m, p, c)` bound
(`TauCeti.IsMPCBound`) asks instead that `χ` be constant on the whole set, and
`TauCeti.mpcNumber m p c κ` is the infimum of those.

The step from `m` to `m + 1` follows Chua: a progression `u + j e`, `0 ≤ j ≤ 2 m p M`, that is
monochromatic for the colouring `t ↦ χ (c t)` gives the first generator `u + m p M e`, and a
row-monochromatic set inside `[1, M]` of the colouring `t ↦ χ (c e t)`, scaled by `c e`, gives
the other generators. A row-monochromatic set with `#κ * m` rows has `m` rows of one colour, and
their generators, in increasing order, generate a monochromatic `(m, p, c)`-set.

## Main definitions

* `TauCeti.IsMPCRowMonoBound m p c κ n`: every colouring of the positive integers in colours `κ`
  has a row-monochromatic `(m, p, c)`-set inside `[1, n]`.
* `TauCeti.mpcRowMonoNumber m p c κ`: the infimum of these lengths `n`.
* `TauCeti.IsMPCBound m p c κ n`: every colouring of the positive integers in colours `κ` has a
  monochromatic `(m, p, c)`-set inside `[1, n]`.
* `TauCeti.mpcNumber m p c κ`: the infimum of these lengths `n`.

## Main results

* `TauCeti.IsMPCRowMonoBound.succ`: for `c ≥ 1`, a bound `M` for `m` and a van der Waerden bound
  `W` for progressions of length `2 m p M + 1` give the bound `c W` for `m + 1`.
* `TauCeti.isMPCRowMonoBound_iff_mpcRowMonoNumber_le`: for finitely many colours and `c ≥ 1`,
  `IsMPCRowMonoBound m p c κ n` holds exactly when `mpcRowMonoNumber m p c κ ≤ n`.
* `TauCeti.mpcRowMonoNumber_one`: `mpcRowMonoNumber 1 p c κ = c` for nonempty `κ`.
* `TauCeti.mpcRowMonoNumber_zero_left`: `mpcRowMonoNumber (m + 1) 0 c κ = c` for nonempty `κ`.
* `TauCeti.mpcRowMonoNumber_succ_le`:
  `mpcRowMonoNumber (m + 1) p c κ ≤ c * vdWNumber (2 * m * p * mpcRowMonoNumber m p c κ + 1) κ`.
  Check: `TauCeti.mpcRowMonoNumber_two_one_one_fin_two_le`, the case `(2, 1, 1)` with two colours.
* `TauCeti.IsMPCRowMonoBound.isMPCBound`: for finitely many colours, a row-monochromatic
  `(M, p, c)` bound with `Nat.card κ * m < M` is an `(m + 1, p, c)` bound.
* `TauCeti.isMPCBound_iff_mpcNumber_le`: for finitely many colours and `c ≥ 1`,
  `IsMPCBound m p c κ n` holds exactly when `mpcNumber m p c κ ≤ n`.
* `TauCeti.mpcNumber_succ_le_mpcRowMonoNumber_of_lt`: for finitely many colours and
  `Nat.card κ * m < M`, `mpcNumber (m + 1) p c κ ≤ mpcRowMonoNumber M p c κ`.
* `TauCeti.mpcNumber_le_mpcRowMonoNumber`: for finitely many colours,
  `mpcNumber m p c κ ≤ mpcRowMonoNumber (Nat.card κ * m + 1) p c κ`.
* `TauCeti.mpcNumber_one`: `mpcNumber 1 p c κ = c` for nonempty `κ`.
* `TauCeti.exists_mono_mpcSet`: **Deuber's theorem**, every finite colouring of the positive
  integers has a monochromatic `(m, p, c)`-set of positive integers.
* `TauCeti.exists_mono_ap_and_diff`: **Brauer's theorem**, every finite colouring has `a, d ≥ 1`
  such that `d, a, a + d, …, a + k d` have one colour, with `a + k d ≤ mpcNumber 2 k 1 κ`.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3: the strengthening of van der Waerden's theorem on p. 27, and the
  Proposition on p. 34 with the deduction of Deuber's theorem that follows it.
-/

public section

open Finset Combinatorics
open scoped Pointwise

namespace TauCeti

/-- A length `n` is a row-monochromatic `(m, p, c)` bound for colours `κ` if every colouring of
the positive integers has generators `x` whose `(m, p, c)`-set lies in `[1, n]` and whose rows
are each monochromatic. -/
def IsMPCRowMonoBound (m p c : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ χ : ℕ → κ, ∃ x : Fin m → ℤ, (∀ z ∈ mpcSet p c x, 1 ≤ z ∧ z ≤ n) ∧
    ∀ j, ∀ z ∈ mpcRow p c x j, ∀ z' ∈ mpcRow p c x j, χ z.toNat = χ z'.toNat

/-- The defining condition for a row-monochromatic `(m, p, c)` bound. -/
theorem isMPCRowMonoBound_iff {m p c n : ℕ} {κ : Type*} :
    IsMPCRowMonoBound m p c κ n ↔ ∀ χ : ℕ → κ, ∃ x : Fin m → ℤ,
      (∀ z ∈ mpcSet p c x, 1 ≤ z ∧ z ≤ n) ∧
        ∀ j, ∀ z ∈ mpcRow p c x j, ∀ z' ∈ mpcRow p c x j, χ z.toNat = χ z'.toNat :=
  Iff.rfl

/-- The row-monochromatic `(m, p, c)` number: the infimum of the row-monochromatic `(m, p, c)`
bounds. It is the least bound when a bound exists, and `0` otherwise. -/
noncomputable def mpcRowMonoNumber (m p c : ℕ) (κ : Type*) : ℕ :=
  sInf {n | IsMPCRowMonoBound m p c κ n}

/-- The row-monochromatic `(m, p, c)` number is the infimum of the bounds. -/
theorem mpcRowMonoNumber_eq_sInf (m p c : ℕ) (κ : Type*) :
    mpcRowMonoNumber m p c κ = sInf {n | IsMPCRowMonoBound m p c κ n} := by
  rfl

variable {m p c n M W : ℕ} {κ : Type*}

/-- Any row-monochromatic `(m, p, c)` bound is at least the row-monochromatic number. -/
theorem IsMPCRowMonoBound.mpcRowMonoNumber_le (h : IsMPCRowMonoBound m p c κ n) :
    mpcRowMonoNumber m p c κ ≤ n :=
  (mpcRowMonoNumber_eq_sInf m p c κ).trans_le (Nat.sInf_le h)

/-- Lengthening the interval preserves a row-monochromatic `(m, p, c)` bound. -/
theorem IsMPCRowMonoBound.mono (h : IsMPCRowMonoBound m p c κ n) (hnM : n ≤ M) :
    IsMPCRowMonoBound m p c κ M := by
  refine isMPCRowMonoBound_iff.2 fun χ ↦ ?_
  obtain ⟨x, hx, hχ⟩ := isMPCRowMonoBound_iff.1 h χ
  exact ⟨x, fun z hz ↦ ⟨(hx z hz).1, (hx z hz).2.trans (by exact_mod_cast hnM)⟩, hχ⟩

/-- With no generators the `(m, p, c)`-set is empty, so every length is a bound. -/
theorem isMPCRowMonoBound_zero (p c : ℕ) (κ : Type*) (n : ℕ) : IsMPCRowMonoBound 0 p c κ n :=
  isMPCRowMonoBound_iff.2 fun _ ↦ ⟨Fin.elim0, fun _ hz ↦ (mem_mpcSet.1 hz).elim fun j _ ↦ j.elim0,
    fun j ↦ j.elim0⟩

/-- With no generators the row-monochromatic number is `0`. -/
@[simp]
theorem mpcRowMonoNumber_zero (p c : ℕ) (κ : Type*) : mpcRowMonoNumber 0 p c κ = 0 :=
  Nat.le_zero.1 (isMPCRowMonoBound_zero p c κ 0).mpcRowMonoNumber_le

/-- A row-monochromatic `(m + 1, p, c)` bound `n` for nonempty `κ` satisfies `1 ≤ c ≤ n`. -/
theorem IsMPCRowMonoBound.mem_Icc [Nonempty κ] (h : IsMPCRowMonoBound (m + 1) p c κ n) :
    c ∈ Set.Icc 1 n := by
  obtain ⟨x, hx, -⟩ := isMPCRowMonoBound_iff.1 h fun _ ↦ Classical.arbitrary κ
  obtain ⟨hc, -, -, hcn⟩ := one_le_and_le_of_forall_mem_mpcSet hx 0
  exact ⟨hc, by exact_mod_cast hcn⟩

/-- For `c = 0` there is no row-monochromatic `(m + 1, p, 0)` bound for nonempty `κ` (each row
contains `0`), and every length is a bound for empty `κ`; in both cases the number is `0`. -/
@[simp]
theorem mpcRowMonoNumber_succ_zero (m p : ℕ) (κ : Type*) : mpcRowMonoNumber (m + 1) p 0 κ = 0 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact Nat.le_zero.1
      (isMPCRowMonoBound_iff.2 fun χ ↦ isEmptyElim (χ 0)).mpcRowMonoNumber_le
  · have hS : {n | IsMPCRowMonoBound (m + 1) p 0 κ n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ by simpa using (IsMPCRowMonoBound.mem_Icc hn).1
    rw [mpcRowMonoNumber_eq_sInf, hS, Nat.sInf_empty]

/-- If the `(m, p, c)`-set of `y` lies in `[1, M]` and `|ν i| ≤ p` for all `i`, then
`|∑ i, ν i * y i| ≤ m p M`. -/
private lemma abs_sum_le_of_mpcSet {y : Fin m → ℤ} (hy : ∀ z ∈ mpcSet p c y, 1 ≤ z ∧ z ≤ M)
    {ν : Fin m → ℤ} (hν : ∀ i, |ν i| ≤ p) : |∑ i, ν i * y i| ≤ (m * p * M : ℕ) := by
  calc |∑ i, ν i * y i| ≤ ∑ i, |ν i * y i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (p * M : ℤ) := sum_le_sum fun i _ ↦ by
        obtain ⟨-, h1, h2, -⟩ := one_le_and_le_of_forall_mem_mpcSet hy i
        rw [abs_mul, abs_of_pos (by omega : 0 < y i)]
        exact mul_le_mul (hν i) h2 (by omega) (Int.natCast_nonneg p)
    _ = (m * p * M : ℕ) := by simp [mul_assoc]

/-- The first row in the step from `m` to `m + 1` lies in the progression `c (a + j e)`,
`j ≤ 2 m p M`, when the later generators are `c e` times generators `y` of an `(m, p, c)`-set
inside `[1, M]`. -/
private lemma exists_eq_of_mem_mpcRow_cons_zero {y : Fin m → ℤ}
    (hy : ∀ z ∈ mpcSet p c y, 1 ≤ z ∧ z ≤ M) (a e : ℕ) {z : ℤ}
    (hz : z ∈ mpcRow p c (Fin.cons ((a + m * p * M * e : ℕ) : ℤ) (((c * e : ℕ) : ℤ) • y)) 0) :
    ∃ j ≤ 2 * (m * p * M), z = ((c * (a + j * e) : ℕ) : ℤ) := by
  rw [mpcRow_cons_zero] at hz
  obtain ⟨ν, hν, rfl⟩ := hz
  have hs := abs_le.1 (abs_sum_le_of_mpcSet hy hν)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (m * p * M : ℕ) + ∑ i, ν i * y i :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hsum : ∑ i, ν i * (((c * e : ℕ) : ℤ) • y) i = (c * e : ℕ) * ∑ i, ν i * y i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
  refine ⟨j, by omega, ?_⟩
  rw [hsum]
  push_cast at hj ⊢
  linear_combination (-(c : ℤ) * e) * hj

/-- A number in the row `j.succ` of the generators `Fin.cons x₀ (d • y)` is `d * w` for a number
`w` in the row `j` of the generators `y`; if the `(m, p, c)`-set of `y` lies in `[1, M]`, then
`w` lies in `[1, M]`. -/
private lemma exists_eq_of_mem_mpcRow_cons_succ {y : Fin m → ℤ}
    (hy : ∀ z ∈ mpcSet p c y, 1 ≤ z ∧ z ≤ M) (x₀ d : ℤ) {j : Fin m} {z : ℤ}
    (hz : z ∈ mpcRow p c (Fin.cons x₀ (d • y) : Fin (m + 1) → ℤ) j.succ) :
    ∃ w ∈ mpcRow p c y j, 1 ≤ w ∧ w ≤ M ∧ z = d * w := by
  rw [mpcRow_cons_succ, mpcRow_smul, Set.mem_smul_set] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, (hy w (mpcRow_subset_mpcSet y j hw)).1, (hy w (mpcRow_subset_mpcSet y j hw)).2,
    smul_eq_mul d w⟩

/-- For `p = 0` and `c ≥ 1`, each row of the constant generators `1` is `{c}`, so `c` is a
row-monochromatic `(m, 0, c)` bound. -/
theorem isMPCRowMonoBound_zero_left (hc : 1 ≤ c) (m : ℕ) (κ : Type*) :
    IsMPCRowMonoBound m 0 c κ c := by
  refine isMPCRowMonoBound_iff.2 fun _ ↦ ⟨fun _ ↦ 1, fun z hz ↦ ?_, fun j z hz z' hz' ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_mpcSet.1 hz
    rw [mpcRow_zero_left, Set.mem_singleton_iff, mul_one] at hj
    rw [hj]
    exact ⟨by exact_mod_cast hc, le_rfl⟩
  · rw [mpcRow_zero_left, Set.mem_singleton_iff] at hz hz'
    rw [hz, hz']

/-- For nonempty `κ` and `m ≥ 1`, the row-monochromatic `(m, 0, c)` number is `c`. -/
@[simp]
theorem mpcRowMonoNumber_zero_left [Nonempty κ] (m c : ℕ) :
    mpcRowMonoNumber (m + 1) 0 c κ = c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact mpcRowMonoNumber_succ_zero m 0 κ
  have hb := isMPCRowMonoBound_zero_left hc (m + 1) κ
  refine le_antisymm hb.mpcRowMonoNumber_le ?_
  rw [mpcRowMonoNumber_eq_sInf]
  exact le_csInf ⟨c, hb⟩ fun n hn ↦ (IsMPCRowMonoBound.mem_Icc hn).2

/-- **The step of Deuber's construction.** For `c ≥ 1`, a row-monochromatic `(m, p, c)` bound `M`
and a van der Waerden bound `W` for progressions of length `2 m p M + 1` give the
row-monochromatic `(m + 1, p, c)` bound `c W`. -/
theorem IsMPCRowMonoBound.succ (hc : 1 ≤ c) (hM : IsMPCRowMonoBound m p c κ M)
    (hW : IsVdWBound (2 * m * p * M + 1) κ W) : IsMPCRowMonoBound (m + 1) p c κ (c * W) := by
  refine isMPCRowMonoBound_iff.2 fun χ ↦ ?_
  obtain ⟨a, e, he, hmem, hχ⟩ := isVdWBound_iff.1 hW fun t ↦ χ (c * t)
  have ha := Finset.mem_Icc.1 (hmem 0 (by omega))
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact isMPCRowMonoBound_iff.1
      ((isMPCRowMonoBound_zero_left hc _ κ).mono (Nat.le_mul_of_pos_right c (by omega))) χ
  obtain ⟨y, hy, hyχ⟩ := isMPCRowMonoBound_iff.1 hM fun t ↦ χ (c * e * t)
  have h2N : 2 * m * p * M = 2 * (m * p * M) := by ring
  rw [h2N] at hmem hχ
  -- The first row: numbers `c (a + j e)` of the progression.
  have hrow0 (z : ℤ) (hz : z ∈ mpcRow p c (Fin.cons ((a + m * p * M * e : ℕ) : ℤ)
      (((c * e : ℕ) : ℤ) • y)) 0) : (1 ≤ z ∧ z ≤ (c * W : ℕ)) ∧ χ z.toNat = χ (c * a) := by
    obtain ⟨j, hj, rfl⟩ := exists_eq_of_mem_mpcRow_cons_zero hy a e hz
    have hj' := Finset.mem_Icc.1 (hmem j (by omega))
    have hle : c * (a + j * e) ≤ c * W := Nat.mul_le_mul_left c hj'.2
    refine ⟨⟨by exact_mod_cast Nat.mul_le_mul hc hj'.1, by exact_mod_cast hle⟩,
      by rw [Int.toNat_natCast]; simpa using hχ j (by omega) 0 (by omega)⟩
  refine ⟨Fin.cons ((a + m * p * M * e : ℕ) : ℤ) (((c * e : ℕ) : ℤ) • y), fun z hz ↦ ?_,
    fun j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_mpcSet.1 hz
    cases j using Fin.cases with
    | zero => exact (hrow0 z hj).1
    | succ j =>
      -- The later rows are `c e` times rows of `y`, inside `[1, c e M] ⊆ [1, c W]`.
      obtain ⟨w, -, hw1, hwM, rfl⟩ := exists_eq_of_mem_mpcRow_cons_succ hy _ _ hj
      have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
      have hW' := Finset.mem_Icc.1 (hmem (2 * (m * p * M)) (by omega))
      have hMN : M ≤ 2 * (m * p * M) := by
        have := Nat.le_mul_of_pos_left M (Nat.mul_pos hm hp)
        omega
      have heM : e * M ≤ W :=
        calc e * M ≤ e * (2 * (m * p * M)) := Nat.mul_le_mul_left e hMN
          _ = 2 * (m * p * M) * e := Nat.mul_comm _ _
          _ ≤ W := by omega
      have hce : (1 : ℤ) ≤ (c * e : ℕ) := by exact_mod_cast Nat.mul_le_mul hc he
      constructor
      · nlinarith
      · calc ((c * e : ℕ) : ℤ) * w ≤ (c * e : ℕ) * (M : ℤ) := by gcongr
          _ ≤ (c * W : ℕ) := by exact_mod_cast (by nlinarith : c * e * M ≤ c * W)
  · cases j using Fin.cases with
    | zero => exact fun z hz z' hz' ↦ (hrow0 z hz).2.trans (hrow0 z' hz').2.symm
    | succ j =>
      intro z hz z' hz'
      obtain ⟨w, hw, hw1, -, rfl⟩ := exists_eq_of_mem_mpcRow_cons_succ hy _ _ hz
      obtain ⟨w', hw', hw1', -, rfl⟩ := exists_eq_of_mem_mpcRow_cons_succ hy _ _ hz'
      rw [Int.toNat_mul (by positivity) (by omega), Int.toNat_mul (by positivity) (by omega),
        Int.toNat_natCast]
      exact hyχ j w hw w' hw'

/-- For finitely many colours and `c ≥ 1` there is a row-monochromatic `(m, p, c)` bound. -/
theorem exists_isMPCRowMonoBound [Finite κ] (hc : 1 ≤ c) (m p : ℕ) :
    ∃ n, IsMPCRowMonoBound m p c κ n := by
  induction m with
  | zero => exact ⟨0, isMPCRowMonoBound_zero p c κ 0⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨W, hW⟩ := exists_isVdWBound (2 * m * p * M + 1) κ
    exact ⟨c * W, hM.succ hc hW⟩

/-- For finitely many colours and `c ≥ 1`, the row-monochromatic `(m, p, c)` bounds are exactly
the lengths at least `mpcRowMonoNumber m p c κ`. -/
theorem isMPCRowMonoBound_iff_mpcRowMonoNumber_le [Finite κ] (hc : 1 ≤ c) :
    IsMPCRowMonoBound m p c κ n ↔ mpcRowMonoNumber m p c κ ≤ n := by
  rw [mpcRowMonoNumber_eq_sInf]
  have h : {n | IsMPCRowMonoBound m p c κ n} = Set.Ici (sInf {n | IsMPCRowMonoBound m p c κ n}) :=
    Nat.eq_Ici_of_nonempty_of_upward_closed (exists_isMPCRowMonoBound hc m p)
      fun _ _ hnM hb ↦ hb.mono hnM
  simpa only [Set.mem_ofPred_eq, Set.mem_Ici] using Set.ext_iff.mp h n

/-- For nonempty `κ`, the row-monochromatic `(1, p, c)` number is `c`: the set is `{c x₀}`, and
`x₀ = 1` is optimal. -/
@[simp]
theorem mpcRowMonoNumber_one [Nonempty κ] (p c : ℕ) : mpcRowMonoNumber 1 p c κ = c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact mpcRowMonoNumber_succ_zero 0 p κ
  -- Each row of the single generator `1` is `{c}`.
  have hrow (j : Fin 1) (z : ℤ) (hz : z ∈ mpcRow p c (fun _ ↦ (1 : ℤ)) j) : z = c := by
    obtain ⟨μ, -, hμ, -, rfl⟩ := mem_mpcRow.1 hz
    rw [Fin.sum_univ_one, mul_one, ← hμ, Fin.fin_one_eq_zero j]
  have hb : IsMPCRowMonoBound 1 p c κ c := isMPCRowMonoBound_iff.2 fun _ ↦
    ⟨fun _ ↦ 1, fun z hz ↦ by
      obtain ⟨j, hj⟩ := mem_mpcSet.1 hz
      rw [hrow j z hj]
      exact ⟨by exact_mod_cast hc, le_rfl⟩,
      fun j z hz z' hz' ↦ by rw [hrow j z hz, hrow j z' hz']⟩
  refine le_antisymm hb.mpcRowMonoNumber_le ?_
  rw [mpcRowMonoNumber_eq_sInf]
  exact le_csInf ⟨c, hb⟩ fun n hn ↦ (IsMPCRowMonoBound.mem_Icc hn).2

/-- For infinitely many colours and `p ≥ 1`, an injective colouring has no row-monochromatic
`(m + 2, p, c)`-set of positive integers: the first row contains `c x₀` and `c x₀ + x₁`. -/
private lemma not_isMPCRowMonoBound_of_infinite [Infinite κ] (hp : 1 ≤ p) :
    ¬IsMPCRowMonoBound (m + 2) p c κ n := fun h ↦ by
  obtain ⟨x, hx, hχ⟩ := isMPCRowMonoBound_iff.1 h (Infinite.natEmbedding κ)
  have hrow := mpcRow_cons_zero (p := p) (c := c) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at hrow
  have hmem : (c : ℤ) * x 0 + x 1 ∈ mpcRow p c x 0 := by
    rw [hrow]
    refine ⟨Pi.single 0 1, fun i ↦ ?_, by simp [Pi.single_apply, ite_mul, Fin.tail]⟩
    rcases eq_or_ne i 0 with rfl | hi
    · simpa using hp
    · simp [hi]
  have h0 := natCast_mul_mem_mpcRow (p := p) (c := c) x 0
  have hz := hx _ (mpcRow_subset_mpcSet x 0 h0)
  have hz' := hx _ (mpcRow_subset_mpcSet x 0 hmem)
  have h1 := (one_le_and_le_of_forall_mem_mpcSet hx 1).2.1
  have := (Infinite.natEmbedding κ).injective (hχ 0 _ h0 _ hmem)
  omega

/-- **The recursive bound** for row-monochromatic `(m, p, c)` numbers by van der Waerden
numbers. For finitely many colours it follows from `IsMPCRowMonoBound.succ`; for infinitely many
colours the left side is `c` (when `m = 0` or `p = 0`) or `0`. -/
theorem mpcRowMonoNumber_succ_le (m p c : ℕ) :
    mpcRowMonoNumber (m + 1) p c κ ≤
      c * vdWNumber (2 * m * p * mpcRowMonoNumber m p c κ + 1) κ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact (mpcRowMonoNumber_succ_zero m p κ).trans_le (Nat.zero_le _)
  rcases finite_or_infinite κ with hκ | hκ
  · exact (((isMPCRowMonoBound_iff_mpcRowMonoNumber_le hc).2 le_rfl).succ hc
      (isVdWBound_iff_vdWNumber_le.2 le_rfl)).mpcRowMonoNumber_le
  -- For infinitely many colours the number is `c` or `0`, and `vdWNumber 1 κ = 1`.
  rcases m with _ | m
  · simp
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hS : {n | IsMPCRowMonoBound (m + 2) p c κ n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hn ↦ not_isMPCRowMonoBound_of_infinite hp hn
  rw [mpcRowMonoNumber_eq_sInf, hS, Nat.sInf_empty]
  exact Nat.zero_le _

/-- Check: with two colours, the row-monochromatic `(2, 1, 1)` number is at most `vdWNumber 3`. -/
theorem mpcRowMonoNumber_two_one_one_fin_two_le :
    mpcRowMonoNumber 2 1 1 (Fin 2) ≤ vdWNumber 3 (Fin 2) := by
  simpa [mpcRowMonoNumber_one] using mpcRowMonoNumber_succ_le (κ := Fin 2) 1 1 1

/-! ### Monochromatic `(m, p, c)`-sets: Deuber's theorem -/

/-- A length `n` is an `(m, p, c)` bound for colours `κ` if every colouring of the positive
integers has generators `x` whose `(m, p, c)`-set lies in `[1, n]` and is monochromatic. -/
def IsMPCBound (m p c : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ χ : ℕ → κ, ∃ x : Fin m → ℤ, (∀ z ∈ mpcSet p c x, 1 ≤ z ∧ z ≤ n) ∧
    ∀ z ∈ mpcSet p c x, ∀ z' ∈ mpcSet p c x, χ z.toNat = χ z'.toNat

/-- The defining condition for an `(m, p, c)` bound. -/
theorem isMPCBound_iff : IsMPCBound m p c κ n ↔ ∀ χ : ℕ → κ, ∃ x : Fin m → ℤ,
    (∀ z ∈ mpcSet p c x, 1 ≤ z ∧ z ≤ n) ∧
      ∀ z ∈ mpcSet p c x, ∀ z' ∈ mpcSet p c x, χ z.toNat = χ z'.toNat :=
  Iff.rfl

/-- The `(m, p, c)` number: the infimum of the `(m, p, c)` bounds. It is the least bound when a
bound exists, and `0` otherwise. -/
noncomputable def mpcNumber (m p c : ℕ) (κ : Type*) : ℕ :=
  sInf {n | IsMPCBound m p c κ n}

/-- The `(m, p, c)` number is the infimum of the bounds. -/
theorem mpcNumber_eq_sInf (m p c : ℕ) (κ : Type*) :
    mpcNumber m p c κ = sInf {n | IsMPCBound m p c κ n} := by
  rfl

/-- Any `(m, p, c)` bound is at least the `(m, p, c)` number. -/
theorem IsMPCBound.mpcNumber_le (h : IsMPCBound m p c κ n) : mpcNumber m p c κ ≤ n :=
  (mpcNumber_eq_sInf m p c κ).trans_le (Nat.sInf_le h)

/-- Lengthening the interval preserves an `(m, p, c)` bound. -/
theorem IsMPCBound.mono (h : IsMPCBound m p c κ n) (hnM : n ≤ M) : IsMPCBound m p c κ M := by
  refine isMPCBound_iff.2 fun χ ↦ ?_
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 h χ
  exact ⟨x, fun z hz ↦ ⟨(hx z hz).1, (hx z hz).2.trans (by exact_mod_cast hnM)⟩, hχ⟩

/-- A monochromatic `(m, p, c)`-set is row-monochromatic, so an `(m, p, c)` bound is a
row-monochromatic one. -/
theorem IsMPCBound.isMPCRowMonoBound (h : IsMPCBound m p c κ n) :
    IsMPCRowMonoBound m p c κ n := by
  refine isMPCRowMonoBound_iff.2 fun χ ↦ ?_
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 h χ
  exact ⟨x, hx, fun j z hz z' hz' ↦
    hχ z (mpcRow_subset_mpcSet x j hz) z' (mpcRow_subset_mpcSet x j hz')⟩

/-- With one generator the `(1, p, c)`-set is a single row, so the `(1, p, c)` bounds are the
row-monochromatic ones. -/
theorem isMPCBound_one_iff : IsMPCBound 1 p c κ n ↔ IsMPCRowMonoBound 1 p c κ n := by
  refine ⟨IsMPCBound.isMPCRowMonoBound, fun h ↦ isMPCBound_iff.2 fun χ ↦ ?_⟩
  obtain ⟨x, hx, hχ⟩ := isMPCRowMonoBound_iff.1 h χ
  refine ⟨x, hx, fun z hz z' hz' ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_mpcSet.1 hz
  obtain ⟨j', hj'⟩ := mem_mpcSet.1 hz'
  rw [Subsingleton.elim j' j] at hj'
  exact hχ j z hj z' hj'

/-- With no generators the `(m, p, c)`-set is empty, so every length is a bound. -/
theorem isMPCBound_zero (p c : ℕ) (κ : Type*) (n : ℕ) : IsMPCBound 0 p c κ n :=
  isMPCBound_iff.2 fun _ ↦ ⟨Fin.elim0, fun _ hz ↦ (mem_mpcSet.1 hz).elim fun j _ ↦ j.elim0,
    fun _ hz ↦ (mem_mpcSet.1 hz).elim fun j _ ↦ j.elim0⟩

/-- With no generators the `(m, p, c)` number is `0`. -/
@[simp]
theorem mpcNumber_zero (p c : ℕ) (κ : Type*) : mpcNumber 0 p c κ = 0 :=
  Nat.le_zero.1 (isMPCBound_zero p c κ 0).mpcNumber_le

/-- For nonempty `κ`, the `(1, p, c)` number is `c`: the set is `{c x₀}`, and `x₀ = 1` is
optimal. -/
@[simp]
theorem mpcNumber_one [Nonempty κ] (p c : ℕ) : mpcNumber 1 p c κ = c := by
  simp only [mpcNumber_eq_sInf, isMPCBound_one_iff, ← mpcRowMonoNumber_eq_sInf,
    mpcRowMonoNumber_one]

/-- For `c = 0` there is no `(m + 1, p, 0)` bound for nonempty `κ` (each row contains `0`), and
every length is a bound for empty `κ`; in both cases the number is `0`. -/
@[simp]
theorem mpcNumber_succ_zero (m p : ℕ) (κ : Type*) : mpcNumber (m + 1) p 0 κ = 0 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact Nat.le_zero.1 (isMPCBound_iff.2 fun χ ↦ isEmptyElim (χ 0)).mpcNumber_le
  · have hS : {n | IsMPCBound (m + 1) p 0 κ n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ by
        simpa using (IsMPCRowMonoBound.mem_Icc hn.isMPCRowMonoBound).1
    rw [mpcNumber_eq_sInf, hS, Nat.sInf_empty]

/-- **Deuber's pigeonhole step.** For finitely many colours, a row-monochromatic
`(M, p, c)` bound with `Nat.card κ * m < M` is an `(m + 1, p, c)` bound: some colour is taken by
more than `m` of the rows, and the generators of `m + 1` of those rows, in increasing order,
generate a monochromatic `(m + 1, p, c)`-set. -/
theorem IsMPCRowMonoBound.isMPCBound [Finite κ] (hM : Nat.card κ * m < M)
    (h : IsMPCRowMonoBound M p c κ n) : IsMPCBound (m + 1) p c κ n := by
  classical
  have := Fintype.ofFinite κ
  refine isMPCBound_iff.2 fun χ ↦ ?_
  obtain ⟨x, hx, hχ⟩ := isMPCRowMonoBound_iff.1 h χ
  -- Colour each row by the colour of its element `c * x j`, and pick `m` rows of one colour.
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun j : Fin M ↦ χ ((c : ℤ) * x j).toNat)
    (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
  obtain ⟨t, hts, htm⟩ := Finset.exists_subset_card_eq hy
  set e := t.orderEmbOfFin htm
  have hcol (z : ℤ) (hz : z ∈ mpcSet p c (x ∘ e)) : χ z.toNat = y := by
    obtain ⟨i, hi⟩ := mem_mpcSet.1 hz
    rw [← (Finset.mem_filter.1 (hts (t.orderEmbOfFin_mem htm i))).2]
    exact hχ (e i) z (mpcRow_comp_orderEmbedding e x i hi) _ (natCast_mul_mem_mpcRow x (e i))
  exact ⟨x ∘ e, fun z hz ↦ hx z (mpcSet_comp_orderEmbedding e x hz),
    fun z hz z' hz' ↦ (hcol z hz).trans (hcol z' hz').symm⟩

/-- **Deuber's theorem** in finite form: for finitely many colours and `c ≥ 1` there is an
`(m, p, c)` bound. -/
theorem exists_isMPCBound [Finite κ] (hc : 1 ≤ c) (m p : ℕ) : ∃ n, IsMPCBound m p c κ n := by
  cases m with
  | zero => exact ⟨0, isMPCBound_zero p c κ 0⟩
  | succ m =>
    obtain ⟨n, hn⟩ := exists_isMPCRowMonoBound (κ := κ) hc (Nat.card κ * m + 1) p
    exact ⟨n, hn.isMPCBound (Nat.lt_succ_self _)⟩

/-- For finitely many colours and `c ≥ 1`, the `(m, p, c)` bounds are exactly the lengths at
least `mpcNumber m p c κ`. -/
theorem isMPCBound_iff_mpcNumber_le [Finite κ] (hc : 1 ≤ c) :
    IsMPCBound m p c κ n ↔ mpcNumber m p c κ ≤ n := by
  rw [mpcNumber_eq_sInf]
  have h : {n | IsMPCBound m p c κ n} = Set.Ici (sInf {n | IsMPCBound m p c κ n}) :=
    Nat.eq_Ici_of_nonempty_of_upward_closed (exists_isMPCBound hc m p)
      fun _ _ hnM hb ↦ hb.mono hnM
  simpa only [Set.mem_ofPred_eq, Set.mem_Ici] using Set.ext_iff.mp h n

/-- For finitely many colours, the `(m + 1, p, c)` number is at most the row-monochromatic
`(M, p, c)` number whenever `Nat.card κ * m < M`. For `c = 0` the left side is `0`. -/
theorem mpcNumber_succ_le_mpcRowMonoNumber_of_lt [Finite κ] {m M : ℕ} (p : ℕ)
    (hM : Nat.card κ * m < M) : mpcNumber (m + 1) p c κ ≤ mpcRowMonoNumber M p c κ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  exact (((isMPCRowMonoBound_iff_mpcRowMonoNumber_le hc).2 le_rfl).isMPCBound
    hM).mpcNumber_le

/-- **The bound in Deuber's theorem**: for finitely many colours, the `(m, p, c)` number is at
most the row-monochromatic `(Nat.card κ * m + 1, p, c)` number. -/
theorem mpcNumber_le_mpcRowMonoNumber [Finite κ] (m p : ℕ) :
    mpcNumber m p c κ ≤ mpcRowMonoNumber (Nat.card κ * m + 1) p c κ := by
  cases m with
  | zero => simp
  | succ m =>
    exact mpcNumber_succ_le_mpcRowMonoNumber_of_lt p
      (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_succ m)))

/-- **Deuber's theorem**: for `c ≥ 1`, every colouring of the positive integers with finitely
many colours has a monochromatic `(m, p, c)`-set of positive integers. -/
theorem exists_mono_mpcSet [Finite κ] (hc : 1 ≤ c) (m p : ℕ) (χ : ℕ → κ) :
    ∃ x : Fin m → ℤ, (∀ z ∈ mpcSet p c x, 0 < z) ∧
      ∀ z ∈ mpcSet p c x, ∀ z' ∈ mpcSet p c x, χ z.toNat = χ z'.toNat := by
  obtain ⟨n, hn⟩ := exists_isMPCBound (κ := κ) hc m p
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 hn χ
  exact ⟨x, fun z hz ↦ (hx z hz).1, hχ⟩

/-! ### Brauer's theorem -/

/-- **Brauer's theorem**: for finitely many colours, every colouring `χ` of the positive integers
has `a, d ≥ 1` such that `d` and the progression `a, a + d, …, a + k d` all have one colour, with
`a + k d` at most the `(2, k, 1)` number. -/
theorem exists_mono_ap_and_diff [Finite κ] (k : ℕ) (χ : ℕ → κ) :
    ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + k * d ≤ mpcNumber 2 k 1 κ ∧
      ∀ j ≤ k, χ d = χ (a + j * d) := by
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1
    ((isMPCBound_iff_mpcNumber_le (m := 2) (p := k) le_rfl).2 le_rfl) χ
  -- The generators `x 0 = a` and `x 1 = d` are positive.
  obtain ⟨-, ha1, -, -⟩ := one_le_and_le_of_forall_mem_mpcSet hx 0
  obtain ⟨-, hd1, -, -⟩ := one_le_and_le_of_forall_mem_mpcSet hx 1
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x 0)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x 1)
  -- The row `0` contains `a + j d` for `j ≤ k`, and the row `1` contains `d`.
  have hmem (j : ℕ) (hj : j ≤ k) : ((a + j * d : ℕ) : ℤ) ∈ mpcSet k 1 x := by
    refine mpcRow_subset_mpcSet x 0 (mem_mpcRow.2 ⟨![1, (j : ℤ)],
      fun i hi ↦ absurd hi (Fin.not_lt_zero i), by simp, fun i hi ↦ ?_,
      by simp [Fin.sum_univ_two, ha, hd]⟩)
    obtain rfl : i = 1 := by omega
    simpa using hj
  have hdmem : (d : ℤ) ∈ mpcSet k 1 x := by
    simpa [hd] using mpcRow_subset_mpcSet x 1 (natCast_mul_mem_mpcRow (p := k) (c := 1) x 1)
  refine ⟨a, d, by omega, by omega, by exact_mod_cast (hx _ (hmem k le_rfl)).2, fun j hj ↦ ?_⟩
  simpa only [Int.toNat_natCast] using hχ _ hdmem _ (hmem j hj)

end TauCeti
