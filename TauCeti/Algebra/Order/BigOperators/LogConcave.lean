/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Second moments of log-concave sequences

Let `w 0, …, w (n - 1)` be nonnegative and log-concave, in the form
`w a * w (b + 1) ≤ w (a + 1) * w b` for `a ≤ b`. Read as the weights of a random variable `Y`
with values in `{0, …, n - 1}`, the rising factorial moment `E[(Y + 1) (Y + 2)]`, which dominates
the second moment `E[(Y + 1)²]`, is at most twice the square of the mean of `Y + 1`,
`E[(Y + 1) (Y + 2)] ≤ 2 (E[Y + 1])²` (`TauCeti.sum_mul_sum_range_add_one_mul_add_two_le`), and the
second moment of `Y + 1/2` is at most twice the square of its mean
(`TauCeti.sum_mul_sum_range_add_half_sq_le`). This is the discrete counterpart of the fact that a
log-concave density on `[0, ∞)` has coefficient of variation at most `1`, with equality for the
exponential law. Geometric weights show that the constant `2` cannot be lowered in either form:
for weights `qᵏ` on all of `ℕ` the first is an equality.

The proof follows the continuous one. The tails `T u = ∑_{u ≤ k < n} w k` are again log-concave
and decrease (`TauCeti.sum_Ico_mul_sum_Ico_add_two_le_sq`), so `T (i + j) T 0 ≤ T i T j`
(`TauCeti.sum_Ico_add_mul_sum_range_le`). Summing over the pairs `(i, j)` with `i + j < n` gives
`T 0 ∑_u (u + 1) T u ≤ (∑_u T u)²`. Up to the normalisation `T 0 = ∑ w`, the sums `∑_u T u` and
`∑_u (u + 1) T u` are `E[Y + 1]` and `E[(Y + 1) (Y + 2)] / 2`.

## Main statements

* `TauCeti.sum_Ico_mul_sum_Ico_add_two_le_sq`: the tails of a nonnegative log-concave sequence
  are log-concave.
* `TauCeti.sum_Ico_add_mul_sum_range_le`: the tails satisfy `T (i + j) T 0 ≤ T i T j`.
* `TauCeti.sum_mul_sum_range_add_one_mul_add_two_le`:
  `(∑ w) (∑ (k + 1) (k + 2) w k) ≤ 2 (∑ (k + 1) w k)²`.
* `TauCeti.sum_mul_sum_range_add_half_sq_le`: `(∑ w) (∑ (k + 1/2)² w k) ≤ 2 (∑ (k + 1/2) w k)²`.

## References

* R. E. Barlow and F. Proschan, *Statistical Theory of Reliability and Life Testing*, Holt,
  Rinehart and Winston, 1975, Chapter 4 (distributions with increasing failure rate are new better
  than used in expectation, and their coefficient of variation is at most `1`).
-/

public section

namespace TauCeti

open Finset

section CommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {w : ℕ → R} {n : ℕ}

/-- The tail `∑_{u ≤ k < n} w k` of a finite sequence. -/
private def tailSum (w : ℕ → R) (n u : ℕ) : R := ∑ k ∈ Ico u n, w k

private theorem tailSum_nonneg (hw : ∀ k < n, 0 ≤ w k) (u : ℕ) : 0 ≤ tailSum w n u :=
  sum_nonneg fun k hk ↦ hw k (mem_Ico.1 hk).2

private theorem tailSum_anti (hw : ∀ k < n, 0 ≤ w k) {u v : ℕ} (h : v ≤ u) :
    tailSum w n u ≤ tailSum w n v :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h) fun k hk _ ↦ hw k (mem_Ico.1 hk).2

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem tailSum_eq_add {u : ℕ} (hu : u < n) :
    tailSum w n u = w u + tailSum w n (u + 1) :=
  sum_eq_sum_Ico_succ_bot hu w

/-- The tails of a log-concave sequence are log-concave. -/
private theorem tailSum_mul_tailSum_le (hw : ∀ k < n, 0 ≤ w k)
    (hlc : ∀ a b, a ≤ b → b + 1 < n → w a * w (b + 1) ≤ w (a + 1) * w b) (b : ℕ) :
    tailSum w n b * tailSum w n (b + 2) ≤ tailSum w n (b + 1) ^ 2 := by
  rcases lt_or_ge (b + 1) n with hb | hb
  · -- `w b T (b + 2) ≤ w (b + 1) T (b + 1)`, comparing the terms `w b w (l + 1) ≤ w (b + 1) w l`.
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have key : w b * tailSum w (n + 1) (b + 2) ≤ w (b + 1) * tailSum w (n + 1) (b + 1) := by
      have hshift : tailSum w (n + 1) (b + 2) = ∑ l ∈ Ico (b + 1) n, w (l + 1) := by
        rw [tailSum, sum_Ico_add' (c := 1)]
      rw [hshift, mul_sum, tailSum, mul_sum]
      calc ∑ l ∈ Ico (b + 1) n, w b * w (l + 1) ≤ ∑ l ∈ Ico (b + 1) n, w (b + 1) * w l :=
            sum_le_sum fun l hl ↦ by
              rw [mem_Ico] at hl
              exact hlc b l (by omega) (by omega)
        _ ≤ ∑ l ∈ Ico (b + 1) (n + 1), w (b + 1) * w l :=
            sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
              fun l hl _ ↦ mul_nonneg (hw _ hb) (hw l (mem_Ico.1 hl).2)
    have e₀ : tailSum w (n + 1) b = w b + tailSum w (n + 1) (b + 1) := tailSum_eq_add (by omega)
    have e₁ : tailSum w (n + 1) (b + 1) = w (b + 1) + tailSum w (n + 1) (b + 2) :=
      tailSum_eq_add hb
    calc tailSum w (n + 1) b * tailSum w (n + 1) (b + 2)
        = w b * tailSum w (n + 1) (b + 2) +
            tailSum w (n + 1) (b + 1) * tailSum w (n + 1) (b + 2) := by rw [e₀]; ring
      _ ≤ w (b + 1) * tailSum w (n + 1) (b + 1) +
            tailSum w (n + 1) (b + 1) * tailSum w (n + 1) (b + 2) := by linarith
      _ = tailSum w (n + 1) (b + 1) ^ 2 := by
            linear_combination (-tailSum w (n + 1) (b + 1)) * e₁
  · have h0 : tailSum w n (b + 2) = 0 := sum_eq_zero fun k hk ↦ by
      rw [mem_Ico] at hk
      omega
    rw [h0, mul_zero]
    positivity

/-- The ratios `T (a + 1) / T a` of the tails decrease. -/
private theorem tailSum_succ_mul_le (hw : ∀ k < n, 0 ≤ w k)
    (hlc : ∀ a b, a ≤ b → b + 1 < n → w a * w (b + 1) ≤ w (a + 1) * w b) {a b : ℕ}
    (hab : b ≤ a) :
    tailSum w n (a + 1) * tailSum w n b ≤ tailSum w n a * tailSum w n (b + 1) := by
  induction a, hab using Nat.le_induction with
  | base => rw [mul_comm]
  | succ a _ ih =>
    have hlog := tailSum_mul_tailSum_le hw hlc a
    have h1 := tailSum_nonneg hw (n := n) (a + 1)
    have hb := tailSum_nonneg hw (n := n) b
    have hb1 := tailSum_nonneg hw (n := n) (b + 1)
    rcases (tailSum_nonneg hw (n := n) a).lt_or_eq with ha | ha
    · refine le_of_mul_le_mul_left ?_ ha
      calc tailSum w n a * (tailSum w n (a + 1 + 1) * tailSum w n b)
          = (tailSum w n a * tailSum w n (a + 2)) * tailSum w n b := by ring
        _ ≤ tailSum w n (a + 1) ^ 2 * tailSum w n b := mul_le_mul_of_nonneg_right hlog hb
        _ = tailSum w n (a + 1) * (tailSum w n (a + 1) * tailSum w n b) := by ring
        _ ≤ tailSum w n (a + 1) * (tailSum w n a * tailSum w n (b + 1)) :=
            mul_le_mul_of_nonneg_left ih h1
        _ = tailSum w n a * (tailSum w n (a + 1) * tailSum w n (b + 1)) := by ring
    · have : tailSum w n (a + 1 + 1) = 0 :=
        le_antisymm (ha ▸ tailSum_anti hw (by omega)) (tailSum_nonneg hw _)
      rw [this, zero_mul]
      positivity

/-- The tails satisfy `T (i + j) T 0 ≤ T i T j`. -/
private theorem tailSum_add_mul_le (hw : ∀ k < n, 0 ≤ w k)
    (hlc : ∀ a b, a ≤ b → b + 1 < n → w a * w (b + 1) ≤ w (a + 1) * w b) (i j : ℕ) :
    tailSum w n (i + j) * tailSum w n 0 ≤ tailSum w n i * tailSum w n j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hr := tailSum_succ_mul_le hw hlc (n := n) (Nat.le_add_left j i)
    have h0 := tailSum_nonneg hw (n := n) 0
    have hi := tailSum_nonneg hw (n := n) i
    have hj1 := tailSum_nonneg hw (n := n) (j + 1)
    rcases (tailSum_nonneg hw (n := n) j).lt_or_eq with hj | hj
    · refine le_of_mul_le_mul_left ?_ hj
      calc tailSum w n j * (tailSum w n (i + (j + 1)) * tailSum w n 0)
          = (tailSum w n (i + j + 1) * tailSum w n j) * tailSum w n 0 := by ring_nf
        _ ≤ (tailSum w n (i + j) * tailSum w n (j + 1)) * tailSum w n 0 :=
            mul_le_mul_of_nonneg_right hr h0
        _ = tailSum w n (j + 1) * (tailSum w n (i + j) * tailSum w n 0) := by ring
        _ ≤ tailSum w n (j + 1) * (tailSum w n i * tailSum w n j) :=
            mul_le_mul_of_nonneg_left ih hj1
        _ = tailSum w n j * (tailSum w n i * tailSum w n (j + 1)) := by ring
    · have : tailSum w n (i + (j + 1)) = 0 :=
        le_antisymm (hj ▸ tailSum_anti hw (by omega)) (tailSum_nonneg hw _)
      rw [this, zero_mul]
      positivity

/-- **The tails of a log-concave sequence are log-concave.** For nonnegative weights
`w 0, …, w (n - 1)` with `w a * w (b + 1) ≤ w (a + 1) * w b` whenever `a ≤ b` and `b + 1 < n`, the
tails `T u = ∑_{u ≤ k < n} w k` satisfy `T b T (b + 2) ≤ T (b + 1)²`. -/
theorem sum_Ico_mul_sum_Ico_add_two_le_sq (hw : ∀ k < n, 0 ≤ w k)
    (hlc : ∀ a b, a ≤ b → b + 1 < n → w a * w (b + 1) ≤ w (a + 1) * w b) (b : ℕ) :
    (∑ k ∈ Ico b n, w k) * ∑ k ∈ Ico (b + 2) n, w k ≤ (∑ k ∈ Ico (b + 1) n, w k) ^ 2 :=
  tailSum_mul_tailSum_le hw hlc b

/-- **Log-concave sequences are new better than used.** For nonnegative weights
`w 0, …, w (n - 1)` with `w a * w (b + 1) ≤ w (a + 1) * w b` whenever `a ≤ b` and `b + 1 < n`, the
tails `T u = ∑_{u ≤ k < n} w k` satisfy `T (i + j) T 0 ≤ T i T j`. -/
theorem sum_Ico_add_mul_sum_range_le (hw : ∀ k < n, 0 ≤ w k)
    (hlc : ∀ a b, a ≤ b → b + 1 < n → w a * w (b + 1) ≤ w (a + 1) * w b) (i j : ℕ) :
    (∑ k ∈ Ico (i + j) n, w k) * ∑ k ∈ range n, w k ≤
      (∑ k ∈ Ico i n, w k) * ∑ k ∈ Ico j n, w k := by
  rw [range_eq_Ico]
  exact tailSum_add_mul_le hw hlc i j

/-- Summing `T (i + j) T 0 ≤ T i T j` over the pairs with `i + j < n`. -/
private theorem tailSum_zero_mul_sum_le (hw : ∀ k < n, 0 ≤ w k)
    (hlc : ∀ a b, a ≤ b → b + 1 < n → w a * w (b + 1) ≤ w (a + 1) * w b) :
    tailSum w n 0 * ∑ u ∈ range n, ((u : R) + 1) * tailSum w n u ≤
      (∑ u ∈ range n, tailSum w n u) ^ 2 := by
  have hpairs : tailSum w n 0 * ∑ u ∈ range n, ((u : R) + 1) * tailSum w n u =
      ∑ u ∈ Ico 0 n, ∑ i ∈ Ico 0 (u + 1), tailSum w n (i + (u - i)) * tailSum w n 0 := by
    rw [mul_sum, range_eq_Ico]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_congr rfl fun i hi ↦ by rw [Nat.add_sub_cancel' (by simpa using hi)], sum_const,
      Nat.card_Ico, nsmul_eq_mul]
    push_cast
    ring
  rw [hpairs, ← sum_Ico_Ico_comm, sq, range_eq_Ico, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  calc ∑ u ∈ Ico i n, tailSum w n (i + (u - i)) * tailSum w n 0
      ≤ ∑ u ∈ Ico i n, tailSum w n i * tailSum w n (u - i) :=
        sum_le_sum fun u _ ↦ tailSum_add_mul_le hw hlc i (u - i)
    _ = ∑ k ∈ range (n - i), tailSum w n i * tailSum w n k := by
        rw [sum_Ico_eq_sum_range]
        simp
    _ ≤ ∑ k ∈ Ico 0 n, tailSum w n i * tailSum w n k := by
        rw [← range_eq_Ico]
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.sub_le n i))
          fun k _ _ ↦ mul_nonneg (tailSum_nonneg hw i) (tailSum_nonneg hw k)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The sum of the tails is the first moment of `Y + 1`. -/
private theorem sum_tailSum (w : ℕ → R) (n : ℕ) :
    ∑ u ∈ range n, tailSum w n u = ∑ k ∈ range n, ((k : R) + 1) * w k := by
  simp only [tailSum, range_eq_Ico]
  rw [sum_Ico_Ico_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  push_cast
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Twice the weighted sum of the tails is the second factorial moment of `Y + 2`. -/
private theorem two_mul_sum_add_one_mul_tailSum (w : ℕ → R) (n : ℕ) :
    2 * ∑ u ∈ range n, ((u : R) + 1) * tailSum w n u =
      ∑ k ∈ range n, ((k : R) + 1) * ((k : R) + 2) * w k := by
  simp only [tailSum, mul_sum, range_eq_Ico]
  rw [sum_Ico_Ico_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sum, ← sum_mul, ← range_eq_Ico]
  -- Gauss's sum `2 ∑_{i ≤ k} (i + 1) = (k + 1) (k + 2)`.
  have h := sum_range_natCast_mul_two (R := R) (k + 2)
  rw [sum_range_succ'] at h
  push_cast at h
  linear_combination h * w k

/-- **Second moments of log-concave sequences.** For nonnegative weights `w 0, …, w (n - 1)` with
`w a * w (b + 1) ≤ w (a + 1) * w b` whenever `a ≤ b` and `b + 1 < n`,
`(∑ w) (∑ (k + 1) (k + 2) w k) ≤ 2 (∑ (k + 1) w k)²`: a random variable `Y` with these weights
has `E[(Y + 1) (Y + 2)] ≤ 2 (E[Y + 1])²`. -/
theorem sum_mul_sum_range_add_one_mul_add_two_le (hw : ∀ k < n, 0 ≤ w k)
    (hlc : ∀ a b, a ≤ b → b + 1 < n → w a * w (b + 1) ≤ w (a + 1) * w b) :
    (∑ k ∈ range n, w k) * ∑ k ∈ range n, ((k : R) + 1) * ((k : R) + 2) * w k ≤
      2 * (∑ k ∈ range n, ((k : R) + 1) * w k) ^ 2 := by
  have h := tailSum_zero_mul_sum_le hw hlc
  rw [sum_tailSum] at h
  have h0 : tailSum w n 0 = ∑ k ∈ range n, w k := by rw [tailSum, range_eq_Ico]
  rw [h0] at h
  rw [← two_mul_sum_add_one_mul_tailSum]
  linear_combination 2 * h

end CommRing

section Field

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {w : ℕ → R} {n : ℕ}

/-- **Second moments of log-concave sequences, centred at half-integers.** For nonnegative weights
`w 0, …, w (n - 1)` with `w a * w (b + 1) ≤ w (a + 1) * w b` whenever `a ≤ b` and `b + 1 < n`,
`(∑ w) (∑ (k + 1/2)² w k) ≤ 2 (∑ (k + 1/2) w k)²`: a random variable `Y` with these weights has
`E[(Y + 1/2)²] ≤ 2 (E[Y + 1/2])²`. -/
theorem sum_mul_sum_range_add_half_sq_le (hw : ∀ k < n, 0 ≤ w k)
    (hlc : ∀ a b, a ≤ b → b + 1 < n → w a * w (b + 1) ≤ w (a + 1) * w b) :
    (∑ k ∈ range n, w k) * ∑ k ∈ range n, ((k : R) + 1 / 2) ^ 2 * w k ≤
      2 * (∑ k ∈ range n, ((k : R) + 1 / 2) * w k) ^ 2 := by
  have h := sum_mul_sum_range_add_one_mul_add_two_le hw hlc
  set W₀ := ∑ k ∈ range n, w k
  set W₁ := ∑ k ∈ range n, (k : R) * w k
  set W₂ := ∑ k ∈ range n, (k : R) ^ 2 * w k
  have e₁ : ∑ k ∈ range n, ((k : R) + 1) * w k = W₁ + W₀ := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by ring
  have e₂ : ∑ k ∈ range n, ((k : R) + 1) * ((k : R) + 2) * w k = W₂ + 3 * W₁ + 2 * W₀ := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have e₃ : ∑ k ∈ range n, ((k : R) + 1 / 2) * w k = W₁ + W₀ / 2 := by
    rw [sum_div, ← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by ring
  have e₄ : ∑ k ∈ range n, ((k : R) + 1 / 2) ^ 2 * w k = W₂ + W₁ + W₀ / 4 := by
    rw [sum_div, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hW₀ : 0 ≤ W₀ := sum_nonneg fun k hk ↦ hw k (mem_range.1 hk)
  have hW₁ : 0 ≤ W₁ := sum_nonneg fun k hk ↦ mul_nonneg (Nat.cast_nonneg k) (hw k (mem_range.1 hk))
  rw [e₁, e₂] at h
  rw [e₃, e₄]
  nlinarith

end Field

end TauCeti
