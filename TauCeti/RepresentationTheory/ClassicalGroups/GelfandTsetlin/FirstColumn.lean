/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Weight

/-!
# Gelfand–Tsetlin patterns supported on their first column

A Gelfand–Tsetlin pattern `P` is supported on its first column when `P i j = 0` for every `i ≠ 0`.
Such a pattern is determined by its weight `g`: the first entry of row `j ≤ n` is the prefix sum
`g₁ + ⋯ + gⱼ`. Conversely, for a nonnegative vector `g`, these prefix sums interlace, so they form
the pattern `TauCeti.GTPattern.firstColumn g`. Its top row is `(g₁ + ⋯ + gₙ, 0, …, 0)`: these are
the patterns of the symmetric powers `Symᵏ ℂⁿ`.

## Main definitions

* `TauCeti.GTPattern.firstColumn g hg`: for `0 ≤ g`, the pattern whose only nonzero entries are
  the first entries `g₁ + ⋯ + gⱼ` of its rows `j`.

## Main results

* `TauCeti.GTPattern.apply_zero_eq_prefixSum_of_forall_ne_zero_eq_zero`: a pattern supported on its
  first column with weight `g` has first entry `g₁ + ⋯ + gⱼ` in row `j`.
* `TauCeti.GTPattern.eq_firstColumn_of_forall_ne_zero_eq_zero`: a pattern supported on its first
  column with nonnegative weight `g` is `TauCeti.GTPattern.firstColumn g hg`.
* `TauCeti.GTPattern.rowWeight_firstColumn`, `TauCeti.GTPattern.topRow_firstColumn`: the weight
  and the top row of `TauCeti.GTPattern.firstColumn g hg`.
-/

public section

open Finset

namespace TauCeti

namespace GTPattern

variable {n : ℕ}

/-- In a pattern supported on its first column, the sum of the first `i` entries of row `j` is the
first entry of row `j` once `i ≠ 0`. -/
theorem sum_range_eq_ite_of_forall_ne_zero_eq_zero {P : GTPattern n}
    (hP : ∀ i j, i ≠ 0 → P i j = 0) (i j : ℕ) :
    ∑ k ∈ range i, P k j = if i = 0 then 0 else P 0 j := by
  split_ifs with hi
  · simp [hi]
  · exact sum_eq_single_of_mem 0 (by simpa using Nat.pos_of_ne_zero hi) fun k _ hk => hP k j hk

/-- In a pattern supported on its first column with weight `g`, the first entry of row `j ≤ n` is
`g₁ + ⋯ + gⱼ`. -/
theorem apply_zero_eq_prefixSum_of_forall_ne_zero_eq_zero {P : GTPattern n}
    (hP : ∀ i j, i ≠ 0 → P i j = 0) {g : Fin n → ℤ} (hw : P.rowWeight = g) {j : ℕ} (hj : j ≤ n) :
    P 0 j = prefixSum j g := by
  rw [← hw, P.prefixSum_rowWeight hj, rowSum_def, sum_range_eq_ite_of_forall_ne_zero_eq_zero hP]
  split_ifs with h
  · simp [h]
  · rfl

/-- The **first-column pattern** of a nonnegative vector `g`: the Gelfand–Tsetlin pattern whose
only nonzero entries are the first entries `g₁ + ⋯ + gⱼ` of its rows `j`. -/
def firstColumn (g : Fin n → ℤ) (hg : 0 ≤ g) : GTPattern n where
  entry i j := if i = 0 ∧ j ≤ n then prefixSum j g else 0
  zeros' := by
    intro i j h
    split_ifs with h'
    · rw [show j = 0 by omega, prefixSum_zero]
    · rfl
  interlacing' := by
    intro i j _ hj
    have h₀ : 0 ≤ prefixSum j g := by simpa using monotone_prefixSum hg (Nat.zero_le j)
    have h₁ : prefixSum j g ≤ prefixSum (j + 1) g := monotone_prefixSum hg (Nat.le_succ j)
    rcases i with _ | i
    · simp only [true_and, hj.le, Nat.succ_le_of_lt hj, ↓reduceIte]
      exact ⟨h₁, by simpa using h₀⟩
    · simp

theorem firstColumn_apply (g : Fin n → ℤ) (hg : 0 ≤ g) (i j : ℕ) :
    firstColumn g hg i j = if i = 0 ∧ j ≤ n then prefixSum j g else 0 :=
  (rfl)

/-- The first-column pattern is supported on its first column. -/
theorem firstColumn_apply_of_ne_zero (g : Fin n → ℤ) (hg : 0 ≤ g) (i j : ℕ) (hi : i ≠ 0) :
    firstColumn g hg i j = 0 := by
  simp [firstColumn_apply, hi]

/-- **A pattern supported on its first column is the first-column pattern of its weight.** The
nonnegativity of the weight is a hypothesis: for `n = 1` every pattern is supported on its first
column, and its weight `P 0 1` may be negative. -/
theorem eq_firstColumn_of_forall_ne_zero_eq_zero {P : GTPattern n}
    (hP : ∀ i j, i ≠ 0 → P i j = 0) {g : Fin n → ℤ} (hg : 0 ≤ g) (hw : P.rowWeight = g) :
    P = firstColumn g hg := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi
  · rw [firstColumn_apply]
    rcases le_or_gt j n with hj | hj
    · rw [ite_eq_left ⟨rfl, hj⟩, apply_zero_eq_prefixSum_of_forall_ne_zero_eq_zero hP hw hj]
    · rw [ite_eq_right fun h => absurd h.2 hj.not_ge, P.entry_eq_zero_of_lt hj]
  · rw [hP i j hi, firstColumn_apply_of_ne_zero g hg i j hi]

/-- Row `j ≤ n` of the first-column pattern of `g` sums to `g₁ + ⋯ + gⱼ`. -/
@[simp]
theorem rowSum_firstColumn (g : Fin n → ℤ) (hg : 0 ≤ g) {j : ℕ} (hj : j ≤ n) :
    (firstColumn g hg).rowSum j = prefixSum j g := by
  rw [rowSum_def, sum_range_eq_ite_of_forall_ne_zero_eq_zero (firstColumn_apply_of_ne_zero g hg),
    firstColumn_apply]
  rcases eq_or_ne j 0 with rfl | h
  · rw [ite_eq_left rfl, prefixSum_zero]
  · rw [ite_eq_right h, ite_eq_left ⟨rfl, hj⟩]

/-- The weight of the first-column pattern of `g` is `g`. -/
@[simp]
theorem rowWeight_firstColumn (g : Fin n → ℤ) (hg : 0 ≤ g) :
    (firstColumn g hg).rowWeight = g := by
  funext r
  rw [rowWeight_eq_rowSum_sub, rowSum_firstColumn g hg r.isLt, rowSum_firstColumn g hg r.isLt.le,
    prefixSum_succ r.isLt, add_sub_cancel_left]

/-- The top row of the first-column pattern of `g` is `(g₁ + ⋯ + gₙ, 0, …, 0)`. -/
@[simp]
theorem topRow_firstColumn (g : Fin n → ℤ) (hg : 0 ≤ g) :
    (firstColumn g hg).topRow = fun i : Fin n => if (i : ℕ) = 0 then ∑ r, g r else 0 := by
  funext i
  simp [topRow_apply, firstColumn_apply, prefixSum_of_le]

end GTPattern

end TauCeti
