/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.MPCSet
public import TauCeti.Combinatorics.VanDerWaerden

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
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
* `TauCeti.IsMPCRowMonoBound.isVdWBound`: the first row of a row-monochromatic
  `(m + 2, p, c)`-set contains a monochromatic progression of length `2 * p + 1`.
* `TauCeti.isMPCRowMonoBound_two_one_iff`, `TauCeti.mpcRowMonoNumber_two_one`: the
  row-monochromatic `(2, p, 1)` bounds are the van der Waerden bounds for progressions of length
  `2 * p + 1`, so `mpcRowMonoNumber 2 p 1 κ = vdWNumber (2 * p + 1) κ` and the recursive bound is
  attained for `m = 1`, `c = 1`.
* `TauCeti.IsMPCRowMonoBound.isMPCBound`: for finitely many colours, a row-monochromatic
  `(M, p, c)` bound with `Nat.card κ * m < M` is an `(m + 1, p, c)` bound.
* `TauCeti.isMPCBound_iff_mpcNumber_le`: for finitely many colours and `c ≥ 1`,
  `IsMPCBound m p c κ n` holds exactly when `mpcNumber m p c κ ≤ n`.
* `TauCeti.mpcNumber_succ_le_mpcRowMonoNumber_of_lt`: for finitely many colours and
  `Nat.card κ * m < M`, `mpcNumber (m + 1) p c κ ≤ mpcRowMonoNumber M p c κ`.
* `TauCeti.mpcNumber_le_mpcRowMonoNumber`: for finitely many colours,
  `mpcNumber m p c κ ≤ mpcRowMonoNumber (Nat.card κ * m + 1) p c κ`.
* `TauCeti.mpcNumber_one`: `mpcNumber 1 p c κ = c` for nonempty `κ`.
* `TauCeti.mpcNumber_zero_left`: `mpcNumber (m + 1) 0 c κ = c` for nonempty `κ`.
* `TauCeti.mpcRowMonoNumber_eq_zero_of_infinite`, `TauCeti.mpcNumber_eq_zero_of_infinite`: for
  infinitely many colours and `p ≥ 1`, both `(m + 2, p, c)` numbers are `0`.
* `TauCeti.isMPCBound_two_one_one_iff`: the `(2, 1, 1)` bounds are the lengths `n` such that every
  colouring has `0 < y < x` with `x + y ≤ n` and `x - y`, `x`, `x + y`, `y` of one colour.
* `TauCeti.mpcRowMonoNumber_le_mpcNumber`: `mpcRowMonoNumber m p c κ ≤ mpcNumber m p c κ`.
* `TauCeti.vdWNumber_le_mpcRowMonoNumber`, `TauCeti.vdWNumber_le_mpcNumber`: for `c ≥ 1`,
  `vdWNumber (2 * p + 1) κ` is at most `mpcRowMonoNumber (m + 2) p c κ` and
  `mpcNumber (m + 2) p c κ`.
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

/-- If there is a row-monochromatic `(m, p, c)` bound, the row-monochromatic `(m, p, c)` number is
one. -/
theorem IsMPCRowMonoBound.isMPCRowMonoBound_mpcRowMonoNumber (h : IsMPCRowMonoBound m p c κ n) :
    IsMPCRowMonoBound m p c κ (mpcRowMonoNumber m p c κ) := by
  rw [mpcRowMonoNumber_eq_sInf]
  exact Nat.sInf_mem (s := {n | IsMPCRowMonoBound m p c κ n}) ⟨n, h⟩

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

/-- A monochromatic `(m, p, c)`-set is row-monochromatic, so an `(m, p, c)` bound is a
row-monochromatic one. -/
theorem IsMPCBound.isMPCRowMonoBound (h : IsMPCBound m p c κ n) :
    IsMPCRowMonoBound m p c κ n := by
  refine isMPCRowMonoBound_iff.2 fun χ ↦ ?_
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 h χ
  exact ⟨x, hx, fun j z hz z' hz' ↦
    hχ z (mpcRow_subset_mpcSet x j hz) z' (mpcRow_subset_mpcSet x j hz')⟩

/-- For `p = 0` and `c ≥ 1`, the set of the constant generators `1` is `{c}`, so `c` is an
`(m, 0, c)` bound. -/
theorem isMPCBound_zero_left (hc : 1 ≤ c) (m : ℕ) (κ : Type*) : IsMPCBound m 0 c κ c := by
  have key (z : ℤ) (hz : z ∈ mpcSet 0 c fun _ : Fin m ↦ (1 : ℤ)) : z = c := by
    obtain ⟨j, hj⟩ := mem_mpcSet.1 hz
    rwa [mpcRow_zero_left, Set.mem_singleton_iff, mul_one] at hj
  refine isMPCBound_iff.2 fun _ ↦ ⟨fun _ ↦ 1, fun z hz ↦ ?_, fun z hz z' hz' ↦ ?_⟩
  · rw [key z hz]
    exact ⟨by exact_mod_cast hc, le_rfl⟩
  · rw [key z hz, key z' hz']

/-- For `p = 0` and `c ≥ 1`, `c` is a row-monochromatic `(m, 0, c)` bound. -/
theorem isMPCRowMonoBound_zero_left (hc : 1 ≤ c) (m : ℕ) (κ : Type*) :
    IsMPCRowMonoBound m 0 c κ c :=
  (isMPCBound_zero_left hc m κ).isMPCRowMonoBound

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

/-- For `c ≥ 1`, the single row of the generator `1` is `{c}`, so `c` is a row-monochromatic
`(1, p, c)` bound. -/
theorem isMPCRowMonoBound_one (hc : 1 ≤ c) (p : ℕ) (κ : Type*) :
    IsMPCRowMonoBound 1 p c κ c := by
  simpa using (isMPCRowMonoBound_zero p c κ 0).succ (W := 1) hc (by simpa using isVdWBound_one κ)

/-- For nonempty `κ`, the row-monochromatic `(1, p, c)` number is `c`: the set is `{c x₀}`, and
`x₀ = 1` is optimal. -/
@[simp]
theorem mpcRowMonoNumber_one [Nonempty κ] (p c : ℕ) : mpcRowMonoNumber 1 p c κ = c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact mpcRowMonoNumber_succ_zero 0 p κ
  have hb := isMPCRowMonoBound_one hc p κ
  refine le_antisymm hb.mpcRowMonoNumber_le ?_
  rw [mpcRowMonoNumber_eq_sInf]
  exact le_csInf ⟨c, hb⟩ fun n hn ↦ (IsMPCRowMonoBound.mem_Icc hn).2

/-- The first row of a row-monochromatic `(m + 2, p, c)`-set contains the monochromatic
progression `c * x 0 + l * x 1`, `-p ≤ l ≤ p`, of length `2 * p + 1` and difference `x 1`, so a
row-monochromatic `(m + 2, p, c)` bound is a van der Waerden bound for progressions of length
`2 * p + 1`. -/
theorem IsMPCRowMonoBound.isVdWBound (h : IsMPCRowMonoBound (m + 2) p c κ n) :
    IsVdWBound (2 * p + 1) κ n := by
  refine isVdWBound_iff.2 fun χ ↦ ?_
  obtain ⟨x, hx, hχ⟩ := isMPCRowMonoBound_iff.1 h χ
  -- The first row contains `c * x 0 + l * x 1` for `|l| ≤ p`.
  have hrow (l : ℤ) (hl : |l| ≤ p) : (c : ℤ) * x 0 + l * x 1 ∈ mpcRow p c x 0 := by
    refine mem_mpcRow_zero.2 ⟨Pi.single 0 l, fun i ↦ ?_, ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · simpa using hl
      · simp [hi]
    · rw [Fintype.sum_eq_single 0 fun i hi ↦ by simp [hi]]
      simp
  have hmem (l : ℤ) (hl : |l| ≤ p) := hx _ (mpcRow_subset_mpcSet x 0 (hrow l hl))
  obtain ⟨-, hx1, -, -⟩ := one_le_and_le_of_forall_mem_mpcSet hx 1
  have ha := (hmem (-p) (by simp)).1
  -- The progression starts at `c * x 0 - p * x 1` and has difference `x 1`.
  have hap (j : ℕ) : (((c * x 0 - p * x 1).toNat + j * (x 1).toNat : ℕ) : ℤ) =
      c * x 0 + (j - p) * x 1 := by
    push_cast
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by omega)]
    ring
  have hl (j : ℕ) (hj : j < 2 * p + 1) : |(j : ℤ) - p| ≤ p := abs_le.2 ⟨by omega, by omega⟩
  refine ⟨(c * x 0 - p * x 1).toNat, (x 1).toNat, by omega, fun j hj ↦ ?_, fun j hj j' hj' ↦ ?_⟩
  · have := hmem _ (hl j hj)
    rw [← hap] at this
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · have := hχ 0 _ (hrow _ (hl j hj)) _ (hrow _ (hl j' hj'))
    rwa [← hap, ← hap, Int.toNat_natCast, Int.toNat_natCast] at this

/-- For infinitely many colours, at least two generators and `p ≥ 1`, a row-monochromatic bound
would be a van der Waerden bound for progressions of length `2 * p + 1 ≥ 2`. So there is none, and
the number is `0`. -/
theorem mpcRowMonoNumber_eq_zero_of_infinite [Infinite κ] (hp : 1 ≤ p) (m c : ℕ) :
    mpcRowMonoNumber (m + 2) p c κ = 0 := by
  have hS : {n | IsMPCRowMonoBound (m + 2) p c κ n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hn ↦ not_isVdWBound_of_infinite (by omega) hn.isVdWBound
  rw [mpcRowMonoNumber_eq_sInf, hS, Nat.sInf_empty]

/-- For `c ≥ 1`, the van der Waerden number for progressions of length `2 * p + 1` is at most the
row-monochromatic `(m + 2, p, c)` number, for every `κ`. For infinitely many colours and `p ≥ 1`
both numbers are `0`. The corresponding statement for bounds is
`TauCeti.IsMPCRowMonoBound.isVdWBound`. -/
theorem vdWNumber_le_mpcRowMonoNumber (hc : 1 ≤ c) (m p : ℕ) (κ : Type*) :
    vdWNumber (2 * p + 1) κ ≤ mpcRowMonoNumber (m + 2) p c κ := by
  rcases finite_or_infinite κ with hκ | hκ
  · exact ((isMPCRowMonoBound_iff_mpcRowMonoNumber_le hc).2 le_rfl).isVdWBound.vdWNumber_le
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using hc
  · exact (vdWNumber_eq_zero_of_infinite (by omega)).trans_le (Nat.zero_le _)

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
      (isVdWBound_vdWNumber _ κ)).mpcRowMonoNumber_le
  -- For infinitely many colours the number is `c` or `0`, and `vdWNumber 1 κ = 1`.
  rcases m with _ | m
  · simp
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact (mpcRowMonoNumber_eq_zero_of_infinite hp m c).trans_le (Nat.zero_le _)

/-- With two generators and `c = 1`, the row-monochromatic `(2, p, 1)` bounds are exactly the van
der Waerden bounds for progressions of length `2 * p + 1`: the first row is the progression
`x 0 + l * x 1`, `-p ≤ l ≤ p`, and the second row is the single number `x 1`. -/
theorem isMPCRowMonoBound_two_one_iff :
    IsMPCRowMonoBound 2 p 1 κ n ↔ IsVdWBound (2 * p + 1) κ n :=
  ⟨IsMPCRowMonoBound.isVdWBound (m := 0), fun h ↦ by
    simpa using (isMPCRowMonoBound_one le_rfl p κ).succ le_rfl (by simpa using h)⟩

/-- The row-monochromatic `(2, p, 1)` number is the van der Waerden number for progressions of
length `2 * p + 1`, for every `κ`. In particular `TauCeti.mpcRowMonoNumber_succ_le` holds with
equality for `m = 1` and `c = 1`. -/
theorem mpcRowMonoNumber_two_one (p : ℕ) (κ : Type*) :
    mpcRowMonoNumber 2 p 1 κ = vdWNumber (2 * p + 1) κ := by
  simp only [mpcRowMonoNumber_eq_sInf, vdWNumber_eq_sInf, isMPCRowMonoBound_two_one_iff]

/-! ### Monochromatic `(m, p, c)`-sets: Deuber's theorem -/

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

/-- If there is an `(m, p, c)` bound, the `(m, p, c)` number is one. -/
theorem IsMPCBound.isMPCBound_mpcNumber (h : IsMPCBound m p c κ n) :
    IsMPCBound m p c κ (mpcNumber m p c κ) := by
  rw [mpcNumber_eq_sInf]
  exact Nat.sInf_mem (s := {n | IsMPCBound m p c κ n}) ⟨n, h⟩

/-- For infinitely many colours, at least two generators and `p ≥ 1`, there is no `(m + 2, p, c)`
bound, since it would be a row-monochromatic one. So the number is `0`. -/
theorem mpcNumber_eq_zero_of_infinite [Infinite κ] (hp : 1 ≤ p) (m c : ℕ) :
    mpcNumber (m + 2) p c κ = 0 := by
  have hS : {n | IsMPCBound (m + 2) p c κ n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hn ↦
      not_isVdWBound_of_infinite (by omega) hn.isMPCRowMonoBound.isVdWBound
  rw [mpcNumber_eq_sInf, hS, Nat.sInf_empty]

/-- Lengthening the interval preserves an `(m, p, c)` bound. -/
theorem IsMPCBound.mono (h : IsMPCBound m p c κ n) (hnM : n ≤ M) : IsMPCBound m p c κ M := by
  refine isMPCBound_iff.2 fun χ ↦ ?_
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 h χ
  exact ⟨x, fun z hz ↦ ⟨(hx z hz).1, (hx z hz).2.trans (by exact_mod_cast hnM)⟩, hχ⟩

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

/-- For nonempty `κ` and `m ≥ 1`, the `(m, 0, c)` number is `c`. -/
@[simp]
theorem mpcNumber_zero_left [Nonempty κ] (m c : ℕ) : mpcNumber (m + 1) 0 c κ = c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact mpcNumber_succ_zero m 0 κ
  have hb := isMPCBound_zero_left hc (m + 1) κ
  exact le_antisymm hb.mpcNumber_le
    (IsMPCRowMonoBound.mem_Icc hb.isMPCBound_mpcNumber.isMPCRowMonoBound).2

/-- The `(2, 1, 1)` bounds: a length `n` is a `(2, 1, 1)` bound exactly when every colouring has
positive integers `y < x` with `x + y ≤ n` such that `x - y`, `x`, `x + y` and `y` have one colour.
These four numbers form the `(2, 1, 1)`-set with generators `x, y`. -/
theorem isMPCBound_two_one_one_iff : IsMPCBound 2 1 1 κ n ↔ ∀ χ : ℕ → κ, ∃ x y : ℕ,
    0 < y ∧ y < x ∧ x + y ≤ n ∧ χ (x - y) = χ x ∧ χ (x + y) = χ x ∧ χ y = χ x := by
  refine isMPCBound_iff.trans <| forall_congr' fun χ ↦
    ⟨fun ⟨x, hx, hχ⟩ ↦ ?_, fun ⟨x, y, hy, hyx, hxy, h₁, h₂, h₃⟩ ↦ ?_⟩
  · -- The four elements of the `(2, 1, 1)`-set; the generators `x 0 > x 1` are positive integers.
    have hmem (z : ℤ) (hz : z = x 0 - x 1 ∨ z = x 0 ∨ z = x 0 + x 1 ∨ z = x 1) :
        z ∈ mpcSet 1 1 x := by
      rw [mpcSet_one_one_fin_two]
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
    have hsub := hmem _ (.inl rfl)
    have hmid := hmem _ (.inr (.inl rfl))
    have hadd := hmem _ (.inr (.inr (.inl rfl)))
    have hgen := hmem _ (.inr (.inr (.inr rfl)))
    have := hx _ hsub
    have := hx _ hadd
    have := hx _ hgen
    refine ⟨(x 0).toNat, (x 1).toNat, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [show (x 0).toNat - (x 1).toNat = (x 0 - x 1).toNat by omega]
      exact hχ _ hsub _ hmid
    · rw [show (x 0).toNat + (x 1).toNat = (x 0 + x 1).toNat by omega]
      exact hχ _ hadd _ hmid
    · exact hχ _ hgen _ hmid
  · simp only [mpcSet_one_one_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    refine ⟨![(x : ℤ), y], by simp; omega, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.toNat_natCast,
      show ((x : ℤ) - y).toNat = x - y by omega, show ((x : ℤ) + y).toNat = x + y by omega]
    grind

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

/-- The row-monochromatic `(m, p, c)` number is at most the `(m, p, c)` number, for every `κ`. -/
theorem mpcRowMonoNumber_le_mpcNumber (m p c : ℕ) (κ : Type*) :
    mpcRowMonoNumber m p c κ ≤ mpcNumber m p c κ := by
  rcases m with _ | _ | m
  · simp
  · simp only [mpcRowMonoNumber_eq_sInf, mpcNumber_eq_sInf, zero_add, isMPCBound_one_iff, le_refl]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact (mpcRowMonoNumber_succ_zero (m + 1) p κ).trans_le (Nat.zero_le _)
  rcases finite_or_infinite κ with hκ | hκ
  · obtain ⟨n, hn⟩ := exists_isMPCBound (κ := κ) hc (m + 2) p
    exact hn.isMPCBound_mpcNumber.isMPCRowMonoBound.mpcRowMonoNumber_le
  -- For infinitely many colours both numbers are `c` if `p = 0`; the left one is `0` if `p ≥ 1`.
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact (mpcRowMonoNumber_eq_zero_of_infinite hp m c).trans_le (Nat.zero_le _)

/-- For `c ≥ 1`, the van der Waerden number for progressions of length `2 * p + 1` is at most the
`(m + 2, p, c)` number, for every `κ`. For infinitely many colours and `p ≥ 1` both numbers are
`0`. -/
theorem vdWNumber_le_mpcNumber (hc : 1 ≤ c) (m p : ℕ) (κ : Type*) :
    vdWNumber (2 * p + 1) κ ≤ mpcNumber (m + 2) p c κ :=
  (vdWNumber_le_mpcRowMonoNumber hc m p κ).trans (mpcRowMonoNumber_le_mpcNumber (m + 2) p c κ)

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
  have hmem (j : ℕ) (hj : j ≤ k) : ((a + j * d : ℕ) : ℤ) ∈ mpcSet k 1 x :=
    mem_mpcSet_fin_two.2 (.inl ⟨j, by simpa using hj, by simp [ha, hd]⟩)
  have hdmem : (d : ℤ) ∈ mpcSet k 1 x := mem_mpcSet_fin_two.2 (.inr (by simp [hd]))
  refine ⟨a, d, by omega, by omega, by exact_mod_cast (hx _ (hmem k le_rfl)).2, fun j hj ↦ ?_⟩
  simpa only [Int.toNat_natCast] using hχ _ hdmem _ (hmem j hj)

end TauCeti
