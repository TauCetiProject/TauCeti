/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Fin.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int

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
* `TauCeti.finsetSum_mem_mpcRow`: for `p ≥ 1`, every sum of the generators over a nonempty set
  `I` of indices lies in the row `I.min'` of the `(m, p, 1)`-set.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, p. 34.
-/

public section

open Finset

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

end TauCeti
