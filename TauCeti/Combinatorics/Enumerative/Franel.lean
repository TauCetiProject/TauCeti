/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Franel numbers

The *Franel numbers* are the sums of cubes of binomial coefficients
`f(n) = ∑ₖ C(n, k)³ = 1, 2, 10, 56, 346, 2252, …`. The sums of the first and second powers, `2ⁿ` and
`C(2n, n)`, satisfy first-order recurrences; for the third powers Franel found the second-order
recurrence
`(n + 2)² f(n + 2) = (7 n² + 21 n + 16) f(n + 1) + 8 (n + 1)² f(n)`.

The proof is by creative telescoping (Zeilberger's algorithm): with `F(n, k) = C(n, k)³` and
`R(n, k) = 4 k³ - 6 (3 n + 5) k² + 3 (n + 2) (9 n + 13) k - 2 (n + 2)² (7 n + 9)`, the function
`G(n, k) = R(n, k) C(n + 1, k - 1)³ / (n + 1)` satisfies
`(n + 2)² F(n + 2, k) - (7 n² + 21 n + 16) F(n + 1, k) - 8 (n + 1)² F(n, k) = G(n, k + 1) - G(n, k)`
for every `k`, and the sum over `k` of the right-hand side telescopes to `0`.

## Main definitions

* `Nat.franel n`: the Franel number `∑ k ∈ range (n + 1), C(n, k)³`.

## Main results

* `Nat.franel_recurrence`: the second-order recurrence of the Franel numbers.
* `Nat.eq_franel_of_recurrence`: in a cancellative semiring of characteristic zero, the recurrence
  and the values `1` and `2` at `0` and `1` determine the Franel numbers.

## References

* J. Franel, *On a question of Laisant*, L'Intermédiaire des Mathématiciens 1 (1894), 45–47.
* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Chapter 6, for creative
  telescoping.
-/

public section

open Finset

namespace Nat

/-- The **Franel number** `f(n) = ∑ₖ C(n, k)³`. -/
def franel (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k ^ 3

theorem franel_def (n : ℕ) : n.franel = ∑ k ∈ range (n + 1), n.choose k ^ 3 :=
  (rfl)

@[simp]
theorem franel_zero : franel 0 = 1 := by
  simp [franel]

@[simp]
theorem franel_one : franel 1 = 2 := by
  simp [franel, sum_range_succ]

/-- The Franel numbers are positive. -/
theorem franel_pos (n : ℕ) : 0 < n.franel :=
  sum_pos (fun _ hk ↦ pow_pos (choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))) 3)
    nonempty_range_add_one

/-- The Franel number `f(n)` is the sum of `C(n, k)³` over any range `k < m` with `n < m`. -/
theorem sum_range_choose_pow_three_of_lt {n m : ℕ} (h : n < m) :
    ∑ k ∈ range m, n.choose k ^ 3 = n.franel := by
  refine (sum_subset (range_subset_range.2 h) fun k _ hk ↦ ?_).symm
  rw [choose_eq_zero_of_lt (by simpa using hk), zero_pow three_ne_zero]

/-- The certificate for the recurrence of the Franel numbers, `G(n, j + 1)` in the notation of the
module docstring. -/
private def franelCertificate (n j : ℕ) : ℚ :=
  (4 * (j + 1) ^ 3 - 6 * (3 * n + 5) * (j + 1) ^ 2 + 3 * (n + 2) * (9 * n + 13) * (j + 1) -
    2 * (n + 2) ^ 2 * (7 * n + 9)) * ((n + 1).choose j : ℚ) ^ 3 / (n + 1)

/-- The telescoping identity behind the recurrence of the Franel numbers. -/
private theorem franelCertificate_succ_sub (n j : ℕ) :
    (n + 2 : ℚ) ^ 2 * ((n + 2).choose (j + 1) : ℚ) ^ 3 -
        (7 * n ^ 2 + 21 * n + 16) * ((n + 1).choose (j + 1) : ℚ) ^ 3 -
        8 * (n + 1) ^ 2 * (n.choose (j + 1) : ℚ) ^ 3 =
      franelCertificate n (j + 1) - franelCertificate n j := by
  have hj : (j + 1 : ℚ) ≠ 0 := j.cast_add_one_ne_zero
  have hn : (n + 1 : ℚ) ≠ 0 := n.cast_add_one_ne_zero
  -- all binomial coefficients are multiples of `u = C(n + 1, j)`
  have hv : ((n + 1).choose (j + 1) : ℚ) = (n + 1 - j) * ((n + 1).choose j : ℚ) / (j + 1) := by
    rw [eq_div_iff hj]
    rcases le_or_gt j (n + 1) with h | h
    · have := congrArg (Nat.cast : ℕ → ℚ) (choose_succ_right_eq (n + 1) j)
      push_cast [Nat.cast_sub h] at this
      linear_combination this
    · simp [choose_eq_zero_of_lt h, choose_eq_zero_of_lt (h.trans (lt_succ_self j))]
  have hw : (n.choose (j + 1) : ℚ) = (n - j) * ((n + 1).choose (j + 1) : ℚ) / (n + 1) := by
    rw [eq_div_iff hn]
    rcases le_or_gt j n with h | h
    · have := congrArg (Nat.cast : ℕ → ℚ) (choose_mul_succ_eq n (j + 1))
      rw [show n + 1 - (j + 1) = n - j by lia] at this
      push_cast [Nat.cast_sub h] at this
      linear_combination this
    · simp [choose_eq_zero_of_lt (h.trans (lt_succ_self j)),
        choose_eq_zero_of_lt (succ_lt_succ h)]
  rw [show n + 2 = n + 1 + 1 from rfl, choose_succ_succ' (n + 1) j]
  push_cast [franelCertificate]
  rw [hw, hv]
  field_simp
  ring

/-- **Franel's recurrence**: the sums `f(n) = ∑ₖ C(n, k)³` satisfy
`(n + 2)² f(n + 2) = (7 n² + 21 n + 16) f(n + 1) + 8 (n + 1)² f(n)`. -/
theorem franel_recurrence (n : ℕ) :
    (n + 2) ^ 2 * (n + 2).franel =
      (7 * n ^ 2 + 21 * n + 16) * (n + 1).franel + 8 * (n + 1) ^ 2 * n.franel := by
  have htel := sum_range_sub (franelCertificate n) (n + 2)
  simp only [← franelCertificate_succ_sub, sum_sub_distrib, ← mul_sum] at htel
  have hsum (m : ℕ) (hm : m < n + 3) :
      ∑ j ∈ range (n + 2), (m.choose (j + 1) : ℚ) ^ 3 = m.franel - 1 := by
    rw [← sum_range_choose_pow_three_of_lt hm, sum_range_succ' _ (n + 2)]
    push_cast
    simp
  rw [hsum _ (by lia), hsum _ (by lia), hsum _ (by lia)] at htel
  have h0 : franelCertificate n (n + 2) = 0 := by simp [franelCertificate]
  have h1 : franelCertificate n 0 =
      (n + 2) ^ 2 - (7 * n ^ 2 + 21 * n + 16) - 8 * (n + 1) ^ 2 := by
    have hn : (n + 1 : ℚ) ≠ 0 := n.cast_add_one_ne_zero
    simp only [franelCertificate, choose_zero_right]
    field_simp
    push_cast
    ring
  rw [h0, h1] at htel
  exact_mod_cast (by linear_combination htel : ((n + 2) ^ 2 * (n + 2).franel : ℚ) =
    (7 * n ^ 2 + 21 * n + 16) * (n + 1).franel + 8 * (n + 1) ^ 2 * n.franel)

/-- A sequence with the values `1` and `2` at `0` and `1` that satisfies the recurrence of the
Franel numbers is the sequence of the Franel numbers. The values lie in any semiring of
characteristic zero in which nonzero elements can be cancelled on the left. -/
theorem eq_franel_of_recurrence {R : Type*} [Semiring R] [IsLeftCancelMulZero R] [CharZero R]
    {f : ℕ → R} (h0 : f 0 = 1) (h1 : f 1 = 2)
    (h : ∀ n : ℕ, (n + 2 : R) ^ 2 * f (n + 2) =
      (7 * n ^ 2 + 21 * n + 16) * f (n + 1) + 8 * (n + 1) ^ 2 * f n) (n : ℕ) :
    f n = n.franel := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more n ih ih' =>
    have hn : (n + 2 : R) ^ 2 ≠ 0 := by
      exact_mod_cast (pow_ne_zero 2 (n + 1).succ_ne_zero : (n + 2) ^ 2 ≠ 0)
    refine mul_left_cancel₀ hn ?_
    rw [h, ih, ih']
    exact_mod_cast (franel_recurrence n).symm

end Nat
