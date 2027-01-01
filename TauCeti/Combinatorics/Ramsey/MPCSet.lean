/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Set.Lattice
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# `(m, p, c)`-sets

For `p, c : ℕ` and generators `x : Fin m → ℤ`, the `j`-th row of the `(m, p, c)`-set is

```text
mpcRow p c x j = {∑ i, μ i * x i | μ i = 0 for i < j, μ j = c, |μ i| ≤ p for i > j},
```

and the `(m, p, c)`-set `mpcSet p c x` is the union of its rows. Deuber's theorem says that for
all `m, p` and `c ≥ 1` and finitely many colours some `(m, p, c)`-set of positive integers is
monochromatic (for `c = 0` and `m ≥ 1` every row contains `0`); this file sets up the sets and
their basic API.

## Main results

* `TauCeti.mpcRow_mono`, `TauCeti.mpcSet_mono`: rows and sets grow with `p`.
* `TauCeti.mpcRow_zero_left`: for `p = 0`, the `j`-th row is `{c * x j}`.
* `TauCeti.one_le_and_le_of_forall_mem_mpcSet`: if `m ≥ 1` and an `(m, p, c)`-set lies in
  `[1, n]`, then `1 ≤ c ≤ n` and each generator lies in `[1, n]`.
* `TauCeti.mpcRow_smul`, `TauCeti.mpcSet_smul`: scaling the generators by `d` scales each row and
  the whole set by `d`.
* `TauCeti.natCast_mul_mem_mpcRow_mul`, `TauCeti.natCast_mul_mem_mpcSet_mul`: multiplying an
  element of a row or of the `(m, p, c)`-set by `d` gives an element of the corresponding row or
  of the `(m, d * p, d * c)`-set.
* `TauCeti.mpcRow_cons_zero`, `TauCeti.mpcRow_cons_succ`: the rows of the set with generators
  `Fin.cons x₀ y`. `TauCeti.mem_mpcRow_zero`: the first row for arbitrary generators.
  `TauCeti.mpcRow_last`: the last row is `{c * x (Fin.last m)}`.
* `TauCeti.lt_of_mpcSet_pos`: if every element of the `(m, p, c)`-set is positive, then every
  generator is positive and `p * ∑ i ∈ Ioi j, x i < c * x j` for every `j`.
* `TauCeti.mpcRow_comp_orderEmbedding`, `TauCeti.mpcSet_comp_orderEmbedding`: for an order
  embedding `e : Fin m' ↪o Fin m`, the row `j` of the generators `x ∘ e` lies in the row `e j` of
  the generators `x`, so `mpcSet p c (x ∘ e) ⊆ mpcSet p c x`.
* `TauCeti.finsetSum_mem_mpcRow`: for `p ≥ 1`, every sum of the generators over a nonempty set
  `I` of indices lies in the row `I.min'` of the `(m, p, 1)`-set.
* `TauCeti.mem_mpcSet_fin_two`: a `(2, p, c)`-set consists of the numbers `c * x 0 + l * x 1` with
  `|l| ≤ p` and of `c * x 1`. For `c = 1` it is an arithmetic progression with `2 p + 1` terms
  together with its common difference; `TauCeti.mpcSet_one_one_fin_two` lists the four elements of
  a `(2, 1, 1)`-set.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, p. 34.
-/

public section

open Finset
open scoped Pointwise

namespace TauCeti

variable {p p' c m : ℕ}

/-- The `j`-th row of the `(m, p, c)`-set with generators `x`: the sums `∑ i, μ i * x i` with
`μ i = 0` for `i < j`, `μ j = c` and `|μ i| ≤ p` for `i > j`. -/
def mpcRow (p c : ℕ) {m : ℕ} (x : Fin m → ℤ) (j : Fin m) : Set ℤ :=
  {z | ∃ μ : Fin m → ℤ, (∀ i < j, μ i = 0) ∧ μ j = c ∧ (∀ i, j < i → |μ i| ≤ p) ∧
    z = ∑ i, μ i * x i}

/-- The defining condition for membership in a row of an `(m, p, c)`-set. -/
@[simp]
theorem mem_mpcRow {x : Fin m → ℤ} {j : Fin m} {z : ℤ} :
    z ∈ mpcRow p c x j ↔ ∃ μ : Fin m → ℤ, (∀ i < j, μ i = 0) ∧ μ j = c ∧
      (∀ i, j < i → |μ i| ≤ p) ∧ z = ∑ i, μ i * x i :=
  Iff.rfl

/-- The `(m, p, c)`-set with generators `x`: the union of its rows. -/
def mpcSet (p c : ℕ) {m : ℕ} (x : Fin m → ℤ) : Set ℤ := ⋃ j, mpcRow p c x j

/-- The `(m, p, c)`-set is the union of its rows. -/
theorem mpcSet_eq_iUnion (p c : ℕ) (x : Fin m → ℤ) : mpcSet p c x = ⋃ j, mpcRow p c x j := by
  rfl

/-- An integer lies in an `(m, p, c)`-set exactly when it lies in one of its rows. -/
@[simp]
theorem mem_mpcSet {x : Fin m → ℤ} {z : ℤ} : z ∈ mpcSet p c x ↔ ∃ j, z ∈ mpcRow p c x j := by
  rw [mpcSet_eq_iUnion, Set.mem_iUnion]

/-- Each row of an `(m, p, c)`-set is contained in the set. -/
theorem mpcRow_subset_mpcSet (x : Fin m → ℤ) (j : Fin m) : mpcRow p c x j ⊆ mpcSet p c x :=
  fun _ hz ↦ mem_mpcSet.2 ⟨j, hz⟩

/-- Rows grow with the bound `p` on the later coefficients. -/
theorem mpcRow_mono (hp : p ≤ p') (x : Fin m → ℤ) (j : Fin m) :
    mpcRow p c x j ⊆ mpcRow p' c x j := fun _ hz ↦ by
  obtain ⟨μ, h0, hc, hle, rfl⟩ := mem_mpcRow.1 hz
  exact mem_mpcRow.2 ⟨μ, h0, hc, fun i hi ↦ (hle i hi).trans (by exact_mod_cast hp), rfl⟩

/-- `(m, p, c)`-sets grow with `p`. -/
theorem mpcSet_mono (hp : p ≤ p') (x : Fin m → ℤ) : mpcSet p c x ⊆ mpcSet p' c x := fun _ hz ↦ by
  obtain ⟨j, hj⟩ := mem_mpcSet.1 hz
  exact mpcRow_subset_mpcSet x j (mpcRow_mono hp x j hj)

/-- For `p = 0`, the `j`-th row is the single number `c * x j`. -/
@[simp]
theorem mpcRow_zero_left (c : ℕ) (x : Fin m → ℤ) (j : Fin m) :
    mpcRow 0 c x j = {(c : ℤ) * x j} := by
  ext z
  simp only [mem_mpcRow, Set.mem_singleton_iff, Nat.cast_zero, abs_nonpos_iff]
  constructor
  · rintro ⟨μ, h0, hc, hle, rfl⟩
    -- All coefficients except the one at `j` vanish.
    have hμ (i : Fin m) (hij : i ≠ j) : μ i * x i = 0 := by
      rcases lt_or_gt_of_ne hij with h | h
      · rw [h0 i h, zero_mul]
      · rw [hle i h, zero_mul]
    rw [sum_eq_single j (fun i _ ↦ hμ i) (by simp), hc]
  · rintro rfl
    refine ⟨Pi.single j (c : ℤ), fun i hi ↦ Pi.single_eq_of_ne hi.ne _, Pi.single_eq_same _ _,
      fun i hi ↦ Pi.single_eq_of_ne hi.ne' _, ?_⟩
    simp [Pi.single_apply, ite_mul]

/-- The `j`-th row contains `c * x j`. -/
theorem natCast_mul_mem_mpcRow (x : Fin m → ℤ) (j : Fin m) : (c : ℤ) * x j ∈ mpcRow p c x j :=
  mpcRow_mono (Nat.zero_le p) x j (by rw [mpcRow_zero_left]; exact Set.mem_singleton _)

/-- If an `(m, p, c)`-set lies in `[1, n]` and `j` is the index of one of its rows, then `c ≥ 1`,
the generator `x j` lies in `[1, n]`, and `c ≤ n`, because `c * x j` lies in the row `j`. For
`m = 0` there is no row, the set is empty, and `c` can be any natural number. -/
theorem one_le_and_le_of_forall_mem_mpcSet {x : Fin m → ℤ} {n : ℤ}
    (hx : ∀ z ∈ mpcSet p c x, 1 ≤ z ∧ z ≤ n) (j : Fin m) :
    1 ≤ c ∧ 1 ≤ x j ∧ x j ≤ n ∧ c ≤ n := by
  obtain ⟨h1, h2⟩ := hx _ (mpcRow_subset_mpcSet x j (natCast_mul_mem_mpcRow x j))
  have hc0 : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  have hxj : 1 ≤ x j := by
    by_contra h
    nlinarith [hc0]
  have hc : (1 : ℤ) ≤ c := by
    by_contra h
    nlinarith [hc0]
  exact ⟨by exact_mod_cast hc, hxj, by nlinarith, by nlinarith⟩

/-- Scaling the generators by `d` scales each row by `d`. -/
theorem mpcRow_smul (d : ℤ) (x : Fin m → ℤ) (j : Fin m) :
    mpcRow p c (d • x) j = d • mpcRow p c x j := by
  have hsum (μ : Fin m → ℤ) : ∑ i, μ i * (d • x) i = d * ∑ i, μ i * x i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
  ext z
  simp only [mem_mpcRow, Set.mem_smul_set, smul_eq_mul, hsum]
  constructor
  · rintro ⟨μ, h0, hc, hle, rfl⟩
    exact ⟨_, ⟨μ, h0, hc, hle, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨μ, h0, hc, hle, rfl⟩, rfl⟩
    exact ⟨μ, h0, hc, hle, rfl⟩

/-- Scaling the generators by `d` scales the `(m, p, c)`-set by `d`. -/
theorem mpcSet_smul (d : ℤ) (x : Fin m → ℤ) : mpcSet p c (d • x) = d • mpcSet p c x := by
  simp only [mpcSet_eq_iUnion, mpcRow_smul, Set.smul_set_iUnion]

/-- Multiplying an element of the row `j` of the `(m, p, c)`-set by `d` gives an element of the
row `j` of the `(m, d * p, d * c)`-set with the same generators. -/
theorem natCast_mul_mem_mpcRow_mul {x : Fin m → ℤ} {j : Fin m} {z : ℤ} (d : ℕ)
    (hz : z ∈ mpcRow p c x j) : (d : ℤ) * z ∈ mpcRow (d * p) (d * c) x j := by
  obtain ⟨μ, h0, hc, hle, rfl⟩ := mem_mpcRow.1 hz
  refine mem_mpcRow.2 ⟨fun i ↦ d * μ i, fun i hi ↦ by simp [h0 i hi], by simp [hc],
    fun i hi ↦ ?_, by simp [mul_sum, mul_assoc]⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hle i hi) (Int.natCast_nonneg d)

/-- Multiplying an element of the `(m, p, c)`-set by `d` gives an element of the
`(m, d * p, d * c)`-set with the same generators. -/
theorem natCast_mul_mem_mpcSet_mul {x : Fin m → ℤ} {z : ℤ} (d : ℕ) (hz : z ∈ mpcSet p c x) :
    (d : ℤ) * z ∈ mpcSet (d * p) (d * c) x := by
  obtain ⟨j, hj⟩ := mem_mpcSet.1 hz
  exact mpcRow_subset_mpcSet x j (natCast_mul_mem_mpcRow_mul d hj)

/-- The first row of the set with generators `Fin.cons x₀ y`: the numbers
`c * x₀ + ∑ i, ν i * y i` with `|ν i| ≤ p` for all `i`. -/
theorem mpcRow_cons_zero (x₀ : ℤ) (y : Fin m → ℤ) :
    mpcRow p c (Fin.cons x₀ y : Fin (m + 1) → ℤ) 0 =
      {z | ∃ ν : Fin m → ℤ, (∀ i, |ν i| ≤ p) ∧ z = c * x₀ + ∑ i, ν i * y i} := by
  ext z
  simp only [mem_mpcRow, Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨μ, -, hc, hle, rfl⟩
    exact ⟨fun i ↦ μ i.succ, fun i ↦ hle i.succ i.succ_pos, by rw [hc]⟩
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨Fin.cons (c : ℤ) ν, fun i hi ↦ absurd hi (Fin.not_lt_zero i), Fin.cons_zero _ _,
      fun i hi ↦ ?_, by simp⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi.ne'
    rw [Fin.cons_succ]
    exact hν i

/-- The row `j.succ` of the set with generators `Fin.cons x₀ y` is the row `j` of the set with
generators `y`. -/
@[simp]
theorem mpcRow_cons_succ (x₀ : ℤ) (y : Fin m → ℤ) (j : Fin m) :
    mpcRow p c (Fin.cons x₀ y : Fin (m + 1) → ℤ) j.succ = mpcRow p c y j := by
  ext z
  simp only [mem_mpcRow, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨μ, h0, hc, hle, rfl⟩
    refine ⟨fun i ↦ μ i.succ, fun i hi ↦ h0 i.succ (Fin.succ_lt_succ_iff.2 hi), hc,
      fun i hi ↦ hle i.succ (Fin.succ_lt_succ_iff.2 hi), ?_⟩
    rw [h0 0 j.succ_pos, zero_mul, zero_add]
  · rintro ⟨ν, h0, hc, hle, rfl⟩
    refine ⟨Fin.cons 0 ν, fun i hi ↦ ?_, by rw [Fin.cons_succ, hc], fun i hi ↦ ?_, by simp⟩
    · cases i using Fin.cases with
      | zero => exact Fin.cons_zero _ _
      | succ i => rw [Fin.cons_succ]; exact h0 i (Fin.succ_lt_succ_iff.1 hi)
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (j.succ_pos.trans hi).ne'
      rw [Fin.cons_succ]
      exact hle i (Fin.succ_lt_succ_iff.1 hi)

/-- The last row is the single number `c * x (Fin.last m)`. -/
@[simp]
theorem mpcRow_last (x : Fin (m + 1) → ℤ) :
    mpcRow p c x (Fin.last m) = {(c : ℤ) * x (Fin.last m)} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (natCast_mul_mem_mpcRow x _))
  intro z hz
  obtain ⟨μ, h0, hc, -, rfl⟩ := mem_mpcRow.1 hz
  rw [Set.mem_singleton_iff, Fin.sum_univ_castSucc,
    sum_eq_zero fun i _ ↦ by rw [h0 _ i.castSucc_lt_last, zero_mul], hc, zero_add]

/-- The first row consists of the numbers `c * x 0 + ∑ i, ν i * x i.succ` with `|ν i| ≤ p`. This is
`mpcRow_cons_zero` for generators that are not given in the form `Fin.cons x₀ y`. -/
theorem mem_mpcRow_zero {x : Fin (m + 1) → ℤ} {z : ℤ} :
    z ∈ mpcRow p c x 0 ↔
      ∃ ν : Fin m → ℤ, (∀ i, |ν i| ≤ p) ∧ z = c * x 0 + ∑ i, ν i * x i.succ := by
  have hrow := mpcRow_cons_zero (p := p) (c := c) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at hrow
  simp only [hrow, Set.mem_ofPred_eq, Fin.tail]

/-- If every element of the `(m, p, c)`-set is positive, then every generator `x j` is positive and
`p * ∑ i ∈ Ioi j, x i < c * x j`. -/
theorem lt_of_mpcSet_pos {x : Fin m → ℤ} (hx : ∀ z ∈ mpcSet p c x, 0 < z) (j : Fin m) :
    0 < x j ∧ (p : ℤ) * ∑ i ∈ Ioi j, x i < c * x j := by
  have hcx := hx _ (mpcRow_subset_mpcSet x j (natCast_mul_mem_mpcRow x j))
  refine ⟨by nlinarith [Int.natCast_nonneg c], ?_⟩
  -- The coefficient `c` at `j`, `-p` after `j` and `0` before `j`.
  have hmem : (c : ℤ) * x j - p * ∑ i ∈ Ioi j, x i ∈ mpcRow p c x j := by
    refine mem_mpcRow.2 ⟨fun i ↦ (if i = j then (c : ℤ) else 0) - if j < i then (p : ℤ) else 0,
      fun i hi ↦ by simp [hi.ne, hi.not_gt], by simp, fun i hi ↦ by simp [hi.ne', hi], ?_⟩
    simp only [sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
      ← sum_filter, filter_lt_eq_Ioi, mul_sum]
  linarith [hx _ (mpcRow_subset_mpcSet x j hmem)]

/-- Passing to the generators `x ∘ e` along an order embedding `e : Fin m' ↪o Fin m`: the row `j`
of `x ∘ e` lies in the row `e j` of `x`. -/
theorem mpcRow_comp_orderEmbedding {m' : ℕ} (e : Fin m' ↪o Fin m) (x : Fin m → ℤ) (j : Fin m') :
    mpcRow p c (x ∘ e) j ⊆ mpcRow p c x (e j) := by
  rintro _ ⟨μ, h0, hc, hle, rfl⟩
  -- Extend the coefficients by `0` off the image of `e`.
  have hext (i : Fin m) (hi : ¬∃ k, e k = i) : Function.extend e μ 0 i = 0 :=
    Function.extend_apply' _ _ _ hi
  refine ⟨Function.extend e μ 0, fun i hi ↦ ?_, by rw [e.injective.extend_apply, hc],
    fun i hi ↦ ?_, ?_⟩
  · by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h0 k (e.lt_iff_lt.1 hi)
    · exact hext i h
  · by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hle k (e.lt_iff_lt.1 hi)
    · rw [hext i h, abs_zero]
      exact Int.natCast_nonneg p
  · exact (extend_zero_dotProduct e.injective μ x).symm

/-- Passing to the generators `x ∘ e` along an order embedding `e : Fin m' ↪o Fin m` shrinks the
`(m, p, c)`-set. -/
theorem mpcSet_comp_orderEmbedding {m' : ℕ} (e : Fin m' ↪o Fin m) (x : Fin m → ℤ) :
    mpcSet p c (x ∘ e) ⊆ mpcSet p c x := fun _ hz ↦ by
  obtain ⟨j, hj⟩ := mem_mpcSet.1 hz
  exact mpcRow_subset_mpcSet x (e j) (mpcRow_comp_orderEmbedding e x j hj)

/-- For `p ≥ 1`, the sum of the generators over a nonempty set `I` of indices lies in the row
`I.min'` of the `(m, p, 1)`-set. -/
theorem finsetSum_mem_mpcRow (hp : 1 ≤ p) (x : Fin m → ℤ) (I : Finset (Fin m))
    (hI : I.Nonempty) : ∑ i ∈ I, x i ∈ mpcRow p 1 x (I.min' hI) := by
  -- Take the coefficient `1` on `I` and `0` elsewhere.
  refine mem_mpcRow.2 ⟨fun i ↦ if i ∈ I then 1 else 0, fun i hi ↦ ?_, by simp [I.min'_mem hI],
    fun i _ ↦ ?_, ?_⟩
  · simp [show i ∉ I from fun h ↦ (I.min'_le i h).not_gt hi]
  · simp only [abs_le]
    split_ifs <;> omega
  · simp [ite_mul]

/-! ### Two generators -/

/-- The first row of a `(2, p, c)`-set consists of the numbers `c * x 0 + l * x 1` with
`|l| ≤ p`. -/
@[simp high]
theorem mem_mpcRow_fin_two_zero {x : Fin 2 → ℤ} {z : ℤ} :
    z ∈ mpcRow p c x 0 ↔ ∃ l : ℤ, |l| ≤ p ∧ z = c * x 0 + l * x 1 := by
  rw [mem_mpcRow_zero]
  exact ⟨fun ⟨ν, hν, hz⟩ ↦ ⟨ν 0, hν 0, by simpa using hz⟩,
    fun ⟨l, hl, hz⟩ ↦ ⟨fun _ ↦ l, fun _ ↦ hl, by simpa using hz⟩⟩

/-- The second row of a `(2, p, c)`-set consists of `c * x 1`. -/
@[simp high]
theorem mem_mpcRow_fin_two_one {x : Fin 2 → ℤ} {z : ℤ} : z ∈ mpcRow p c x 1 ↔ z = c * x 1 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, mpcRow_last, Set.mem_singleton_iff]

/-- A `(2, p, c)`-set consists of the numbers `c * x 0 + l * x 1` with `|l| ≤ p` and of
`c * x 1`. -/
@[simp high]
theorem mem_mpcSet_fin_two {x : Fin 2 → ℤ} {z : ℤ} :
    z ∈ mpcSet p c x ↔ (∃ l : ℤ, |l| ≤ p ∧ z = c * x 0 + l * x 1) ∨ z = c * x 1 := by
  rw [mem_mpcSet, Fin.exists_fin_two, mem_mpcRow_fin_two_zero, mem_mpcRow_fin_two_one]

/-- A `(2, 1, 1)`-set consists of the four numbers `x 0 - x 1`, `x 0`, `x 0 + x 1` and `x 1`. -/
theorem mpcSet_one_one_fin_two (x : Fin 2 → ℤ) :
    mpcSet 1 1 x = {x 0 - x 1, x 0, x 0 + x 1, x 1} := by
  ext z
  simp only [mem_mpcSet_fin_two, abs_le, Set.mem_insert_iff, Set.mem_singleton_iff, Nat.cast_one,
    one_mul]
  constructor
  · rintro (⟨l, ⟨hl₁, hl₂⟩, rfl⟩ | rfl)
    · obtain rfl | rfl | rfl : l = -1 ∨ l = 0 ∨ l = 1 := by omega
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact .inl ⟨-1, by omega, by omega⟩
    · exact .inl ⟨0, by omega, by omega⟩
    · exact .inl ⟨1, by omega, by omega⟩
    · exact .inr rfl

/-- Check: the generators `3, 1` give the `(2, 1, 1)`-set `{2, 3, 4, 1}`. -/
theorem mpcSet_one_one_three_one : mpcSet 1 1 ![3, 1] = {2, 3, 4, 1} := by
  rw [mpcSet_one_one_fin_two]
  norm_num

end TauCeti
