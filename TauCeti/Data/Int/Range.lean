/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Range

/-!
# Lists of consecutive integers

Mathlib's `Int.range a b` is the list `[a, a + 1, …, b - 1]`. This file splits such a list at an
intermediate integer, translates it, and compares products over it with products over
`Finset.Ico`.

## Main results

* `Int.range_append_range`: `[a, b)` followed by `[b, c)` is `[a, c)`.
* `Int.map_add_right_range`: translating `[a, b)` by `c` gives `[a + c, b + c)`.
* `Int.prod_map_range`: a product over `[a, b)` as a product over `Finset.Ico a b`.
-/

public section

namespace Int

/-- There are no integers in `[a, b)` exactly when `b ≤ a`. -/
@[simp]
theorem range_eq_nil {a b : ℤ} : range a b = [] ↔ b ≤ a := by
  simp [range]

/-- The only integer in `[a, a + 1)` is `a`. -/
@[simp]
theorem range_succ_singleton (a : ℤ) : range a (a + 1) = [a] := by
  simp [range]

/-- The integers in `[a, b)` followed by those in `[b, c)` are those in `[a, c)`. -/
theorem range_append_range {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    range a b ++ range b c = range a c := by
  obtain ⟨m, rfl⟩ := Int.le.dest hab
  obtain ⟨n, rfl⟩ := Int.le.dest hbc
  have h : a + m + n - a = (m + n : ℕ) := by lia
  rw [range, range, range, h, toNat_natCast, List.range_add]
  simp [Function.comp_def, add_assoc]

/-- Translating the integers in `[a, b)` by `c` gives those in `[a + c, b + c)`. -/
theorem map_add_right_range (a b c : ℤ) : (range a b).map (· + c) = range (a + c) (b + c) := by
  simp [range, Function.comp_def, add_right_comm]

/-- The product of the values of `f` over the list of the integers in `[a, b)`, as a product over
`Finset.Ico a b`. -/
@[to_additive /-- The sum of the values of `f` over the list of the integers in `[a, b)`, as a sum
over `Finset.Ico a b`. -/]
theorem prod_map_range {M : Type*} [CommMonoid M] (f : ℤ → M) (a b : ℤ) :
    ((range a b).map f).prod = ∏ i ∈ Finset.Ico a b, f i := by
  rw [Ico_eq_finset_map, Finset.prod_map, ← List.toFinset_range,
    List.prod_toFinset _ List.nodup_range]
  simp [range, Function.comp_def]

end Int
