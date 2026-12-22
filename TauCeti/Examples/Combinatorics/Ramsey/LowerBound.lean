/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Ramsey.LowerBound
import TauCeti.Combinatorics.Ramsey.SmallValues
import TauCeti.Combinatorics.Ramsey.UpperBound

/-!
# Regression examples: Erdős's lower bound for Ramsey numbers

These examples exercise Erdős's counting criterion `n.choose k * 2 < 2 ^ k.choose 2 → n < R(k, k)`
(`TauCeti.lt_ramseyNumber_of_choose_mul_two_lt`), its form for any number of colours
(`TauCeti.lt_ramseyNumber_const_of_choose_mul_card_lt`) and the exponential bound
`2 ^ k < R(k, k) ^ 2` for `k ≥ 3` (`TauCeti.two_pow_lt_ramseyNumber_sq`), through public
statements only:

* the exact range of `n` allowed by the two-colour criterion for each `k ≤ 6`: no `n` for `k = 0`,
  `n = 0` for `k = 1`, and `n ≤ 1`, `3`, `6`, `11`, `17` for `k = 2, …, 6`;
* the bounds these ranges give, compared with the exact values `R(2, 2) = 2`, `R(3, 3) = 6` and
  `R(4, 4) = 18`, and with the binomial upper bounds `R(5, 5) ≤ 70` and `R(6, 6) ≤ 252`;
* the range for triangles in three colours, `n ≤ 4`, against `R(3, 3, 3) = 17`;
* the exponential bound: the values of `R(k, k) ^ 2` for `k ≤ 2`, where it fails, and for
  `k = 3, 4`; for `3 ≤ k ≤ 6`, the integer square root of `2 ^ k` satisfying the criterion; and
  the inequality `2 ^ (k + 2) < (k !) ^ 2` behind it, which holds for `k = 3` and fails for
  `k = 2`.

Since `n.choose k` is monotone in `n`, the set of `n` satisfying the criterion is closed downwards,
so each range is fixed by the largest `n` satisfying it and the failure at the next one.

## References

* P. Erdős, *Some remarks on the theory of graphs*, Bulletin of the American Mathematical Society
  53 (1947), 292–294: Theorem 1 and inequality (1) in its proof.
* R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canadian
  Journal of Mathematics 7 (1955), 1–7: the values `R(3, 3) = 6`, `R(4, 4) = 18` and
  `R(3, 3, 3) = 17`.
-/

open Nat TauCeti

/-! ### The ranges of the criterion -/

-- For `k = 0` the two-colour criterion never holds: `1 * 2 < 1` is false.
example (n : ℕ) : ¬n.choose 0 * 2 < 2 ^ (0 : ℕ).choose 2 := by simp

-- For `k = 1` it holds only for `n = 0`.
example (n : ℕ) : n.choose 1 * 2 < 2 ^ (1 : ℕ).choose 2 ↔ n = 0 := by simp

-- For `k = 2, …, 6` it holds exactly for `n ≤ 1`, `3`, `6`, `11` and `17`, and with three colours
-- and `k = 3` exactly for `n ≤ 4`. Since `n.choose k` is monotone in `n`, a range is `n ≤ N` as
-- soon as the criterion holds at `N` and fails at `N + 1`.
example :
    (∀ n : ℕ, n.choose 2 * 2 < 2 ^ (2 : ℕ).choose 2 ↔ n ≤ 1) ∧
    (∀ n : ℕ, n.choose 3 * 2 < 2 ^ (3 : ℕ).choose 2 ↔ n ≤ 3) ∧
    (∀ n : ℕ, n.choose 4 * 2 < 2 ^ (4 : ℕ).choose 2 ↔ n ≤ 6) ∧
    (∀ n : ℕ, n.choose 5 * 2 < 2 ^ (5 : ℕ).choose 2 ↔ n ≤ 11) ∧
    (∀ n : ℕ, n.choose 6 * 2 < 2 ^ (6 : ℕ).choose 2 ↔ n ≤ 17) ∧
    (∀ n : ℕ, n.choose 3 * 3 < 3 ^ (3 : ℕ).choose 2 ↔ n ≤ 4) := by
  have range (r k N : ℕ) (hN : N.choose k * r < r ^ k.choose 2)
      (hN' : ¬(N + 1).choose k * r < r ^ k.choose 2) (n : ℕ) :
      n.choose k * r < r ^ k.choose 2 ↔ n ≤ N :=
    ⟨fun h ↦ not_lt.1 fun hn ↦ hN' ((Nat.mul_le_mul_right r (choose_le_choose k hn)).trans_lt h),
      fun hn ↦ (Nat.mul_le_mul_right r (choose_le_choose k hn)).trans_lt hN⟩
  exact ⟨range 2 2 1 (by decide) (by decide), range 2 3 3 (by decide) (by decide),
    range 2 4 6 (by decide) (by decide), range 2 5 11 (by decide) (by decide),
    range 2 6 17 (by decide) (by decide), range 3 3 4 (by decide) (by decide)⟩

-- For `k = 3` the first failure is an equality: `(4).choose 3 * 2 = 8 = 2 ^ 3`.
example : (4 : ℕ).choose 3 * 2 = 2 ^ (3 : ℕ).choose 2 := by decide

/-! ### The bounds from the criterion against the known values -/

-- `0 < R(1, 1) = 1` and `1 < R(2, 2) = 2`: the criterion is sharp for `k ≤ 2`.
example : 0 < ramseyNumber ![1, 1] := lt_ramseyNumber_of_choose_mul_two_lt (by decide)

example : 1 < ramseyNumber ![2, 2] := lt_ramseyNumber_of_choose_mul_two_lt (by decide)

example : ramseyNumber ![2, 2] = 2 := ramseyNumber_two_left 2

-- `3 < R(3, 3)`, against `R(3, 3) = 6`.
example : 3 < ramseyNumber ![3, 3] := lt_ramseyNumber_of_choose_mul_two_lt (by decide)

example : ramseyNumber ![3, 3] = 6 := ramseyNumber_three_three

-- `6 < R(4, 4)`, against `R(4, 4) = 18`.
example : 6 < ramseyNumber ![4, 4] := lt_ramseyNumber_of_choose_mul_two_lt (by decide)

example : ramseyNumber ![4, 4] = 18 := ramseyNumber_four_four

-- With the binomial upper bound, `12 ≤ R(5, 5) ≤ 70` and `18 ≤ R(6, 6) ≤ 252`.
example : 11 < ramseyNumber ![5, 5] ∧ ramseyNumber ![5, 5] ≤ 70 :=
  ⟨lt_ramseyNumber_of_choose_mul_two_lt (by decide), ramseyNumber_fin_two_le_choose 4 4⟩

example : 17 < ramseyNumber ![6, 6] ∧ ramseyNumber ![6, 6] ≤ 252 :=
  ⟨lt_ramseyNumber_of_choose_mul_two_lt (by decide), ramseyNumber_fin_two_le_choose 5 5⟩

-- With three colours, `4 < R(3, 3, 3)`, against `R(3, 3, 3) = 17`.
example : 4 < ramseyNumber ![3, 3, 3] := by
  have h := lt_ramseyNumber_const_of_choose_mul_card_lt (K := Fin 3) (n := 4) (k := 3)
    (by decide)
  rwa [show (fun _ : Fin 3 ↦ 3) = ![3, 3, 3] by decide] at h

example : ramseyNumber ![3, 3, 3] = 17 := ramseyNumber_three_three_three

/-! ### The exponential bound -/

-- It fails for `k = 2`: `2 ^ 2 = 4 = R(2, 2) ^ 2`.
example : ramseyNumber ![2, 2] ^ 2 = 2 ^ 2 := by rw [ramseyNumber_two_left]

-- For `k = 1` and `k = 0` the right side is `R(1, 1) ^ 2 = 1` and `R(0, 0) ^ 2 = 0`.
example : ramseyNumber ![1, 1] = 1 :=
  ramseyNumber_eq_one_iff.2 ⟨by decide, 0, rfl⟩

example : ramseyNumber ![0, 0] = 0 := ramseyNumber_eq_zero_iff.2 ⟨0, rfl⟩

-- For `k = 3` and `k = 4` the bounds `8 < 36` and `16 < 324`, against the exact values.
example : 2 ^ 3 < ramseyNumber ![3, 3] ^ 2 := two_pow_lt_ramseyNumber_sq le_rfl

example : ramseyNumber ![3, 3] ^ 2 = 36 := by simp [ramseyNumber_three_three]

example : 2 ^ 4 < ramseyNumber ![4, 4] ^ 2 := two_pow_lt_ramseyNumber_sq (by decide)

example : ramseyNumber ![4, 4] ^ 2 = 324 := by simp [ramseyNumber_four_four]

-- The integer square roots of `2 ^ k` for `k = 3, …, 6` are `2`, `4`, `5` and `8`, and each
-- satisfies the criterion, as the proof of the exponential bound uses.
example : Nat.sqrt (2 ^ 3) = 2 ∧ (2 : ℕ).choose 3 * 2 < 2 ^ (3 : ℕ).choose 2 :=
  ⟨(eq_sqrt.2 (by decide)).symm, by decide⟩

example : Nat.sqrt (2 ^ 4) = 4 ∧ (4 : ℕ).choose 4 * 2 < 2 ^ (4 : ℕ).choose 2 :=
  ⟨(eq_sqrt.2 (by decide)).symm, by decide⟩

example : Nat.sqrt (2 ^ 5) = 5 ∧ (5 : ℕ).choose 5 * 2 < 2 ^ (5 : ℕ).choose 2 :=
  ⟨(eq_sqrt.2 (by decide)).symm, by decide⟩

example : Nat.sqrt (2 ^ 6) = 8 ∧ (8 : ℕ).choose 6 * 2 < 2 ^ (6 : ℕ).choose 2 :=
  ⟨(eq_sqrt.2 (by decide)).symm, by decide⟩

-- The factorial inequality `2 ^ (k + 2) < (k !) ^ 2` holds for `k = 3` (`32 < 36`) and fails
-- for `k = 2` (`16 > 4`); for `k = 2` the criterion fails at `n = Nat.sqrt (2 ^ 2) = 2`.
example : 2 ^ (3 + 2) < (3 !) ^ 2 := by decide

example : (2 !) ^ 2 < 2 ^ (2 + 2) := by decide

example : Nat.sqrt (2 ^ 2) = 2 ∧ ¬(2 : ℕ).choose 2 * 2 < 2 ^ (2 : ℕ).choose 2 :=
  ⟨(eq_sqrt.2 (by decide)).symm, by decide⟩
