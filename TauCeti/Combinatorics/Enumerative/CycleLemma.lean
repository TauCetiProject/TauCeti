/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# The cycle lemma for walks with steps at least `-1`

Let `y₀, …, y_{t-1}` be integers at least `-1` with `k + y₀ + ⋯ + y_{t-1} = 0` for some `k ∈ ℕ`.
The cycle lemma says that exactly `k` of the `t` cyclic rotations `y_r, y_{r+1}, …, y_{r+t-1}`
(indices mod `t`) drive a walk `k + y_r + ⋯ + y_{r+s-1}` that stays positive at every time
`s < t`. For `k = 1` it is the count behind the Catalan numbers and the Lagrange inversion
formula; summed against an exchangeable law of the steps it gives the hitting-time theorem for
skip-free random walks.

## Main results

* `TauCeti.card_filter_forall_pos_rotate_eq`: the cycle lemma.

## Implementation notes

The steps are extended periodically. The extended walk loses `k` over each period, a rotation is
good exactly when the walk one period later sets a strict running minimum, and since the walk moves
down one unit at a time its running minimum drops by one at each such time, hence `k` times in a
period.

## References

* A. Dvoretzky and Th. Motzkin, *A problem of arrangements*, Duke Math. J. 14 (1947).
* J. Pitman, *Combinatorial Stochastic Processes*, Lemma 6.1.
-/

public section

open Finset

namespace TauCeti

/-- The running minimum `min (P 0, …, P j)` of an integer sequence. -/
private abbrev runningMin (P : ℕ → ℤ) (j : ℕ) : ℤ :=
  (range (j + 1)).inf' nonempty_range_add_one P

private theorem runningMin_succ (P : ℕ → ℤ) (j : ℕ) :
    runningMin P (j + 1) = min (runningMin P j) (P (j + 1)) := by
  simp [runningMin, range_add_one, inf'_insert, min_comm]

/-- For a walk whose steps are at least `-1`, the times `a + 1, …, a + n` at which the walk is
strictly below all its earlier values are as many as the running minimum drops between the
times `a` and `a + n`. -/
private theorem card_filter_forall_lt_lt_eq {P : ℕ → ℤ} (hP : ∀ j, P j - 1 ≤ P (j + 1))
    (a n : ℕ) :
    (#{r ∈ range n | ∀ i < r + (a + 1), P (r + (a + 1)) < P i} : ℤ) =
      runningMin P a - runningMin P (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmin := runningMin_succ P (a + n)
    have hle : runningMin P (a + n) ≤ P (a + n) := inf'_le _ (by simp)
    have hiff : (∀ i < n + (a + 1), P (n + (a + 1)) < P i) ↔
        P (a + n + 1) < runningMin P (a + n) := by
      rw [show n + (a + 1) = a + n + 1 by omega, runningMin, lt_inf'_iff]
      simp
    rw [range_add_one, filter_insert, show a + (n + 1) = a + n + 1 by omega, hmin]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), Nat.cast_add, ih, Nat.cast_one]
      have := hP (a + n)
      have := hiff.1 h
      rw [min_eq_right this.le]
      omega
    · rw [ih, min_eq_left (not_lt.1 (fun h' ↦ h (hiff.2 h')))]

/-- A walk that loses `k` over every period of length `a + 1` loses exactly `k` from its running
minimum over the first period. -/
private theorem runningMin_add_period {P : ℕ → ℤ} {a k : ℕ}
    (hper : ∀ j, P (j + (a + 1)) = P j - k) :
    runningMin P (a + (a + 1)) = runningMin P a - k := by
  obtain ⟨i₀, hi₀, hi₀eq⟩ := exists_mem_eq_inf' (nonempty_range_add_one (n := a)) P
  refine le_antisymm ?_ (le_inf'_iff _ _ |>.2 fun i hi ↦ ?_)
  · refine (inf'_le P (b := i₀ + (a + 1)) (by simp at hi₀ ⊢; omega)).trans ?_
    rw [hper, runningMin, hi₀eq]
  · simp only [mem_range] at hi
    by_cases hia : i < a + 1
    · have : runningMin P a ≤ P i := inf'_le P (by simpa using hia)
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + (a + 1) := ⟨i - (a + 1), by omega⟩
      have : runningMin P a ≤ P j := inf'_le P (by simp; omega)
      rw [hper]
      omega

/-- For a walk that loses `k ≥ 0` over every period of length `a + 1`, a value below the values
of the preceding period is below all earlier values. -/
private theorem forall_lt_lt_of_period {P : ℕ → ℤ} {a k : ℕ}
    (hper : ∀ j, P (j + (a + 1)) = P j - k) {r : ℕ}
    (h : ∀ s < a + 1, P (r + (a + 1)) < P (r + s)) : ∀ i < r + (a + 1), P (r + (a + 1)) < P i := by
  rw [hper] at h ⊢
  -- Induction on the number of periods separating `i` from the window `[r, r + a]`.
  have key : ∀ n i, r ≤ i + n * (a + 1) → i < r + (a + 1) → P r - k < P i := by
    intro n
    induction n with
    | zero =>
      intro i h₁ h₂
      have := h (i - r) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at this
      omega
    | succ n ih =>
      intro i h₁ h₂
      by_cases hri : r ≤ i
      · exact ih i (by omega) h₂
      · have := ih (i + (a + 1)) (by rw [Nat.succ_mul] at h₁; omega) (by omega)
        rw [hper] at this
        omega
  exact fun i hi ↦ key r i (by have := Nat.le_mul_of_pos_right r (by omega : 0 < a + 1); omega) hi

/-- **The cycle lemma** (Dvoretzky–Motzkin, for walks with steps at least `-1`). Let
`y₀, …, y_{t-1}` be integers at least `-1` with `k + y₀ + ⋯ + y_{t-1} = 0`. Among the `t` cyclic
rotations `y_r, y_{r+1}, …, y_{r+t-1}` (indices mod `t`), exactly `k` keep the walk
`k + y_r + ⋯ + y_{r+s-1}` positive at every time `s < t`. -/
theorem card_filter_forall_pos_rotate_eq {y : ℕ → ℤ} {k t : ℕ} (hy : ∀ i < t, -1 ≤ y i)
    (hsum : (k : ℤ) + ∑ i ∈ range t, y i = 0) :
    #{r ∈ range t | ∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, y ((r + i) % t)} = k := by
  rcases t with _ | a
  · simp only [range_zero, sum_empty, add_zero, Nat.cast_eq_zero] at hsum
    simp [hsum]
  -- `P` is the walk driven by the periodic extension of `y`; it loses `k` over every period.
  set P : ℕ → ℤ := fun j ↦ ∑ i ∈ range j, y (i % (a + 1)) with hPdef
  have hstep : ∀ j, P j - 1 ≤ P (j + 1) := fun j ↦ by
    have := hy _ (Nat.mod_lt j a.succ_pos)
    simp only [hPdef, sum_range_succ]
    omega
  have hper : ∀ j, P (j + (a + 1)) = P j - k := fun j ↦ by
    simp only [hPdef]
    rw [sum_range_add, sum_range_add_mod]
    omega
  have hrot : ∀ r s, ∑ i ∈ range s, y ((r + i) % (a + 1)) = P (r + s) - P r := fun r s ↦ by
    simp only [hPdef, sum_range_add]
    omega
  -- A rotation `r` keeps its walk positive exactly when `P (r + t)` is a strict running minimum.
  have hfilter : ∀ r, (∀ s < a + 1, 0 < (k : ℤ) + ∑ i ∈ range s, y ((r + i) % (a + 1))) ↔
      ∀ i < r + (a + 1), P (r + (a + 1)) < P i := fun r ↦ by
    refine ⟨fun h ↦ forall_lt_lt_of_period hper fun s hs ↦ ?_, fun h s hs ↦ ?_⟩
    · have := h s hs
      rw [hrot] at this
      rw [hper]
      omega
    · have := h (r + s) (by omega)
      rw [hrot]
      rw [hper] at this
      omega
  rw [filter_congr fun r _ ↦ hfilter r]
  -- Such running minima occur exactly `k` times in a period.
  have hcount := card_filter_forall_lt_lt_eq hstep a (a + 1)
  rw [runningMin_add_period hper] at hcount
  omega

end TauCeti
