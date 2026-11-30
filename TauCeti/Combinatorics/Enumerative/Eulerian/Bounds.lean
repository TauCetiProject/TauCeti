/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative bounds on Eulerian numbers

This file proves the quantitative Appendix C bounds (Lemmas C.3–C.5) of Lawrence–Sawin on the
descent-indexed Eulerian numbers `TauCeti.eulerianNumber n q` defined in
`TauCeti.Combinatorics.Enumerative.Eulerian` (which already provides Lemmas C.1–C.2:
`eulerianNumber_le_add_one_pow`, `eulerianNumber_le_factorial`,
`add_one_pow_le_add_eulerianNumber`, and `sub_le_eulerianNumber`).
In particular, the specialized quadratic comparisons
(`TauCeti.two_mul_eulerianNumber_lt_mul_sub_one` and `TauCeti.mul_eulerianNumber_two_lt_sq`) are
used to rule out candidate exterior-power weight multiplicities in the Lawrence–Sawin
big-monodromy argument.

## Main definitions

* `TauCeti.eulerianRec`: the computable row-based Pascal recurrence agreeing with
  `TauCeti.eulerianNumber` (`TauCeti.eulerianNumber_eq_eulerianRec`).

## Main results

* `TauCeti.one_sub_exp_neg_one_mul_pow_le_eulerianNumber`:
  `(1 - Real.exp (-1)) * ((q : ℝ) + 1) ^ n ≤ eulerianNumber n q` when
  `(q : ℝ) + 1 < n / (Real.log (n + 1) + 1)`.
* `TauCeti.two_mul_eulerianNumber_lt_mul_sub_one`:
  `2 * eulerianNumber n (3 * r - 2) < eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1)`
  for `3 ≤ r ≤ n - 2`.
* `TauCeti.mul_eulerianNumber_two_lt_sq`:
  `27 * eulerianNumber n 2 < eulerianNumber n 1 ^ 2` for `11 ≤ n`.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  Annals of Mathematics 202 (2025), Appendix C, Lemmas C.3–C.5
  (arXiv:2004.09046v5, PDF pp. 116–118).
-/

public section

open Finset

namespace TauCeti

/-- Computable row-based Pascal recurrence for `eulerianNumber n q`. -/
@[expose] def eulerianRec (n q : ℕ) : ℕ :=
  (@Nat.rec (fun _ => List ℕ) [1] (fun _ row =>
    1 :: List.zipWith (fun k p => (k + 2) * p.1 + (row.length - 1 - k) * p.2)
      (List.range row.length) (List.zip (row.drop 1 ++ [0]) row)) n).getD q 0

private def eulerianRowStep (row : List ℕ) : List ℕ :=
  1 :: List.zipWith (fun k p => (k + 2) * p.1 + (row.length - 1 - k) * p.2)
    (List.range row.length) (List.zip (row.drop 1 ++ [0]) row)

private def eulerianRow (n : ℕ) : List ℕ :=
  @Nat.rec (fun _ => List ℕ) [1] (fun _ => eulerianRowStep) n

private lemma eulerianRow_succ (n : ℕ) :
    eulerianRow (n + 1) = eulerianRowStep (eulerianRow n) := rfl

private lemma eulerianRowStep_tail_length (row : List ℕ) :
    (List.zipWith (fun k p => (k + 2) * p.1 + (row.length - 1 - k) * p.2)
      (List.range row.length) (List.zip (row.drop 1 ++ [0]) row)).length = row.length := by
  simp only [List.length_zipWith, List.length_range, List.length_zip, List.length_append,
    List.length_drop, List.length_singleton]
  omega

private lemma eulerianRow_length (n : ℕ) : (eulerianRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eulerianRow_succ, eulerianRowStep, List.length_cons, eulerianRowStep_tail_length, ih]

private lemma list_drop_one_append_zero_getElem (row : List ℕ) {k : ℕ} (hk : k < row.length) :
    (row.drop 1 ++ [0])[k]'(by
      simp only [List.length_append, List.length_drop, List.length_singleton]; omega) =
      row.getD (k + 1) 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge (k + 1) row.length with hk1 | hk1
  · have hlt_drop : k < (row.drop 1).length := by simp; omega
    rw [List.getElem_append_left hlt_drop, List.getElem_drop,
      List.getElem?_eq_getElem hk1, Option.getD_some]
    congr 1; omega
  · rw [List.getElem_append_right (by simp only [List.length_drop]; omega)]
    simp [List.getElem?_eq_none hk1]

private lemma eulerianRow_succ_getD_succ (n k : ℕ) :
    (eulerianRow (n + 1)).getD (k + 1) 0 =
      if k < (eulerianRow n).length then
        (k + 2) * (eulerianRow n).getD (k + 1) 0 +
          ((eulerianRow n).length - 1 - k) * (eulerianRow n).getD k 0
      else 0 := by
  rw [eulerianRow_succ]
  set row := eulerianRow n
  dsimp only [eulerianRowStep]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  split_ifs with hk
  · have hk' : k < (List.zipWith _ _ _).length := (eulerianRowStep_tail_length row).symm ▸ hk
    rw [List.getElem?_eq_getElem hk', Option.getD_some, List.getElem_zipWith]
    simp only [List.getElem_range, List.getElem_zip]
    rw [list_drop_one_append_zero_getElem row hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  · rw [List.getElem?_eq_none (by rw [eulerianRowStep_tail_length]; exact Nat.le_of_not_lt hk),
      Option.getD_none]

private lemma eulerianRow_getD (n q : ℕ) :
    (eulerianRow n).getD q 0 = eulerianNumber n q := by
  induction n generalizing q with
  | zero => cases q <;> simp [eulerianRow, eulerianNumber_eq_zero_of_sub_one_lt]
  | succ n ih =>
    cases q with
    | zero => simp [eulerianRow, eulerianRowStep]
    | succ k =>
      rw [eulerianRow_succ_getD_succ, eulerianRow_length]
      split_ifs with hk
      · rw [ih (k + 1), ih k, Nat.add_sub_cancel, eulerianNumber_succ_succ]
      · exact (eulerianNumber_eq_zero_of_le (by omega) (by omega)).symm

private lemma eulerianRec_eq_eulerianRow_getD (n q : ℕ) :
    eulerianRec n q = (eulerianRow n).getD q 0 := by
  refine congrArg (fun l : List ℕ => l.getD q 0) ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eulerianRow_succ]
    exact congrArg eulerianRowStep ih

/-- `eulerianNumber` agrees with the computable row-based recurrence `eulerianRec`. -/
theorem eulerianNumber_eq_eulerianRec (n q : ℕ) : eulerianNumber n q = eulerianRec n q := by
  rw [eulerianRec_eq_eulerianRow_getD, eulerianRow_getD]

/-- Real lower bound on Eulerian numbers with few descents (Lawrence–Sawin, Lemma C.3):
for `(q : ℝ) + 1 < n / (Real.log (n + 1) + 1)`,
`(1 - Real.exp (-1)) * ((q : ℝ) + 1) ^ n ≤ eulerianNumber n q`. -/
theorem one_sub_exp_neg_one_mul_pow_le_eulerianNumber {n q : ℕ}
    (hq : (q : ℝ) + 1 < (n : ℝ) / (Real.log ((n : ℝ) + 1) + 1)) :
    (1 - Real.exp (-1)) * ((q : ℝ) + 1) ^ n ≤ (eulerianNumber n q : ℝ) := by
  have hc1 : ((q : ℝ) + 1) ^ n ≤ ((n : ℝ) + 1) * (q : ℝ) ^ n + (eulerianNumber n q : ℝ) := by
    exact_mod_cast add_one_pow_le_add_eulerianNumber n q
  have hkey := mul_pow_lt_exp_neg_one_mul_pow (Nat.cast_nonneg q) hq
  linarith

private lemma eulerianNumber_two_ge_66 {n : ℕ} (hn : 5 ≤ n) : 66 ≤ eulerianNumber n 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [eulerianNumber_eq_eulerianRec]
    decide
  | succ m _hm ih =>
    rw [eulerianNumber_succ_succ]
    calc
      66 ≤ 3 * 66 := by omega
      _ ≤ 3 * eulerianNumber m 2 := Nat.mul_le_mul_left 3 ih
      _ ≤ 3 * eulerianNumber m 2 + (m - 1) * eulerianNumber m 1 := Nat.le_add_right _ _

private lemma eulerianNumber_ge_66_of_three_le {n r : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n - 2) :
    66 ≤ eulerianNumber n (r - 1) := by
  have hn : 5 ≤ n := by omega
  rcases le_or_gt (r - 1) (n / 2) with hle | hgt
  · exact (eulerianNumber_two_ge_66 hn).trans
      (eulerianNumber_le_of_le_of_two_mul_le (by omega) (by omega))
  · have hsym : eulerianNumber n (n - 3) = eulerianNumber n 2 := by
      simpa [show n - 1 - 2 = n - 3 by omega] using
        eulerianNumber_symm (n := n) (q := 2) (by omega)
    calc
      66 ≤ eulerianNumber n 2 := eulerianNumber_two_ge_66 hn
      _ = eulerianNumber n (n - 3) := hsym.symm
      _ ≤ eulerianNumber n (r - 1) :=
        eulerianNumber_le_of_le_of_le_two_mul_add_two (by omega) (by omega)

/-- For `11 ≤ n`, `27 * eulerianNumber n 2 < eulerianNumber n 1 ^ 2`
(Lawrence–Sawin, Lemma C.5). -/
theorem mul_eulerianNumber_two_lt_sq {n : ℕ} (hn : 11 ≤ n) :
    27 * eulerianNumber n 2 < eulerianNumber n 1 ^ 2 := by
  have h : 27 * n ≤ eulerianNumber n 1 ∧ 27 * eulerianNumber n 2 < eulerianNumber n 1 ^ 2 := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [eulerianNumber_eq_eulerianRec, eulerianNumber_eq_eulerianRec]
      decide
    | succ m _hm ih =>
      rcases ih with ⟨ha, hb⟩
      have ha_succ : eulerianNumber (m + 1) 1 = 2 * eulerianNumber m 1 + m := by
        rw [eulerianNumber_succ_succ, eulerianNumber_zero_right, mul_one, Nat.sub_zero]
      have hb_succ : eulerianNumber (m + 1) 2 =
          3 * eulerianNumber m 2 + (m - 1) * eulerianNumber m 1 := by
        rw [eulerianNumber_succ_succ]
      refine ⟨?_, ?_⟩
      · rw [ha_succ]
        omega
      · rw [ha_succ, hb_succ]
        have h1 : 27 * (m - 1) * eulerianNumber m 1 ≤ eulerianNumber m 1 ^ 2 := by
          calc
            27 * (m - 1) * eulerianNumber m 1 ≤ 27 * m * eulerianNumber m 1 := by
              gcongr; omega
            _ ≤ eulerianNumber m 1 * eulerianNumber m 1 := Nat.mul_le_mul_right _ ha
            _ = eulerianNumber m 1 ^ 2 := (sq _).symm
        nlinarith
  exact h.2

private lemma two_mul_66_64_mul_pow_eight_lt {n : ℕ} (hn : 21 ≤ n) :
    2 * 66 * 64 * 8 ^ n < 65 * 25 * 9 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m _hm ih =>
    calc
      2 * 66 * 64 * 8 ^ (m + 1) = 8 * (2 * 66 * 64 * 8 ^ m) := by rw [pow_succ']; ring
      _ < 8 * (65 * 25 * 9 ^ m) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ 9 * (65 * 25 * 9 ^ m) := Nat.mul_le_mul_right _ (by omega)
      _ = 65 * 25 * 9 ^ (m + 1) := by rw [pow_succ']; ring

private lemma mul_sq_le_sixtySix_mul_sub_one {n r : ℕ} (h66 : 66 ≤ eulerianNumber n (r - 1)) :
    (65 : ℝ) * 64 * (eulerianNumber n (r - 1) : ℝ) ^ 2 ≤
      66 * 64 * ((eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) : ℕ) : ℝ) := by
  have h66r : (66 : ℝ) ≤ (eulerianNumber n (r - 1) : ℝ) := by exact_mod_cast h66
  have hpos : 1 ≤ eulerianNumber n (r - 1) := by omega
  rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  nlinarith

private lemma pow_sq_le_sq_eulerianNumber {n s : ℕ} (hs : 1 ≤ s)
    (hcutoff : (s : ℝ) < (n : ℝ) / (Real.log ((n : ℝ) + 1) + 1)) :
    (25 : ℝ) / 64 * ((s : ℝ) ^ 2) ^ n ≤ (eulerianNumber n (s - 1) : ℝ) ^ 2 := by
  have hlow := one_sub_exp_neg_one_mul_pow_le_eulerianNumber (n := n) (q := s - 1) (by
    rwa [Nat.cast_sub hs, Nat.cast_one, sub_add_cancel])
  have hlow' : (5 : ℝ) / 8 * (s : ℝ) ^ n ≤ (eulerianNumber n (s - 1) : ℝ) := by
    rw [Nat.cast_sub hs, Nat.cast_one, sub_add_cancel] at hlow
    exact (mul_le_mul_of_nonneg_right five_eighths_lt_one_sub_exp_neg_one.le
      (by positivity)).trans hlow
  calc
    (25 : ℝ) / 64 * ((s : ℝ) ^ 2) ^ n = ((5 : ℝ) / 8 * (s : ℝ) ^ n) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]; norm_num
    _ ≤ (eulerianNumber n (s - 1) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hlow' 2

private lemma two_mul_eulerianNumber_lt_of_scaled_bounds {n r : ℕ} {C N X : ℝ}
    (hC : 0 < C) (h66 : 66 ≤ eulerianNumber n (r - 1))
    (hnum : C * (eulerianNumber n (3 * r - 2) : ℝ) ≤ N)
    (hconst : 2 * 66 * 64 * N < 65 * 25 * C * X)
    (hsq : (25 : ℝ) / 64 * X ≤ (eulerianNumber n (r - 1) : ℝ) ^ 2) :
    2 * eulerianNumber n (3 * r - 2) <
      eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) := by
  have hprod := mul_sq_le_sixtySix_mul_sub_one h66
  have hA : 66 * 64 * C * ((2 : ℝ) * (eulerianNumber n (3 * r - 2) : ℝ)) ≤
      2 * 66 * 64 * N := by nlinarith
  have hB : 65 * 25 * C * X ≤ 66 * 64 * C *
      ((eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) : ℕ) : ℝ) := by
    have h1 : 65 * 25 * X ≤ 65 * 64 * (eulerianNumber n (r - 1) : ℝ) ^ 2 := by linarith
    have h2 : 65 * 25 * X ≤ 66 * 64 *
        ((eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) : ℕ) : ℝ) := h1.trans hprod
    calc
      65 * 25 * C * X = C * (65 * 25 * X) := by ring
      _ ≤ C * (66 * 64 * ((eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hC.le
      _ = _ := by ring
  exact_mod_cast lt_of_mul_lt_mul_left ((hA.trans_lt hconst).trans_le hB) (by positivity)

private lemma two_mul_eulerianNumber_lt_of_small_r {n r : ℕ} (hn : 21 ≤ n) (hr : 3 ≤ r)
    (h66 : 66 ≤ eulerianNumber n (r - 1))
    (hsmall : (r : ℝ) < (n : ℝ) / (Real.log ((n : ℝ) + 1) + 1)) :
    2 * eulerianNumber n (3 * r - 2) <
      eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) := by
  have hsq := pow_sq_le_sq_eulerianNumber (by omega : 1 ≤ r) hsmall
  have hup : (eulerianNumber n (3 * r - 2) : ℝ) ≤ (3 * (r : ℝ) - 1) ^ n := by
    have hup_nat : (eulerianNumber n (3 * r - 2) : ℝ) ≤ (((3 * r - 2 : ℕ) : ℝ) + 1) ^ n := by
      exact_mod_cast eulerianNumber_le_add_one_pow n (3 * r - 2)
    have hr_eq : ((3 * r - 2 : ℕ) : ℝ) + 1 = 3 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * r)]; push_cast; ring
    exact hup_nat.trans_eq (by rw [hr_eq])
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hup2 : 9 ^ n * (eulerianNumber n (3 * r - 2) : ℝ) ≤ 8 ^ n * ((r : ℝ) ^ 2) ^ n := by
    calc
      9 ^ n * (eulerianNumber n (3 * r - 2) : ℝ)
          ≤ 9 ^ n * (3 * (r : ℝ) - 1) ^ n := mul_le_mul_of_nonneg_left hup (by positivity)
      _ = (9 * (3 * (r : ℝ) - 1)) ^ n := (mul_pow _ _ _).symm
      _ ≤ (8 * (r : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by nlinarith) (by nlinarith) n
      _ = 8 ^ n * ((r : ℝ) ^ 2) ^ n := mul_pow _ _ _
  have hnat_r : (2 : ℝ) * 66 * 64 * 8 ^ n < 65 * 25 * 9 ^ n := by
    exact_mod_cast two_mul_66_64_mul_pow_eight_lt hn
  have hconst : 2 * 66 * 64 * (8 ^ n * ((r : ℝ) ^ 2) ^ n) <
      65 * 25 * 9 ^ n * ((r : ℝ) ^ 2) ^ n := by
    simpa only [mul_assoc] using
      mul_lt_mul_of_pos_right hnat_r (by positivity : 0 < ((r : ℝ) ^ 2) ^ n)
  exact two_mul_eulerianNumber_lt_of_scaled_bounds (by positivity) h66 hup2 hconst hsq

private lemma two_mul_eulerianNumber_lt_of_large_r {n r : ℕ} (hn : 21 ≤ n) (hlt : 3 * r - 2 < n)
    (h66 : 66 ≤ eulerianNumber n (r - 1))
    (hlarge : (n : ℝ) / (Real.log ((n : ℝ) + 1) + 1) ≤ (r : ℝ)) :
    2 * eulerianNumber n (3 * r - 2) <
      eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) := by
  set r₀ : ℕ := Nat.sqrt (n - 1) + 1
  have hr₀_lt := natSqrt_pred_add_one_lt_div_log hn
  have hr₀_le_r : r₀ ≤ r := by exact_mod_cast (hr₀_lt.trans_le hlarge).le
  have hmono : eulerianNumber n (r₀ - 1) ≤ eulerianNumber n (r - 1) :=
    eulerianNumber_le_of_le_of_two_mul_le (by omega) (by omega)
  have hsq_r₀ := pow_sq_le_sq_eulerianNumber (Nat.succ_pos _) hr₀_lt
  have hn_sq : (n : ℝ) ≤ (r₀ : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_sqrt_pred_add_one_sq n
  have hsq : (25 : ℝ) / 64 * (n : ℝ) ^ n ≤ (eulerianNumber n (r - 1) : ℝ) ^ 2 := by
    calc
      (25 : ℝ) / 64 * (n : ℝ) ^ n ≤ (25 : ℝ) / 64 * ((r₀ : ℝ) ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn_sq n) (by norm_num)
      _ ≤ (eulerianNumber n (r₀ - 1) : ℝ) ^ 2 := hsq_r₀
      _ ≤ (eulerianNumber n (r - 1) : ℝ) ^ 2 := by gcongr
  have hfact_nat : 2 * 66 * 64 * n.factorial < 65 * 25 * n ^ n := by
    have h6 := Nat.six_mul_factorial_le_pow (by omega : 4 ≤ n)
    calc
      2 * 66 * 64 * n.factorial = 1408 * (6 * n.factorial) := by ring
      _ ≤ 1408 * n ^ n := Nat.mul_le_mul_left 1408 h6
      _ < 1625 * n ^ n := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have hnum : (1 : ℝ) * (eulerianNumber n (3 * r - 2) : ℝ) ≤ (n.factorial : ℝ) := by
    rw [one_mul]; exact_mod_cast eulerianNumber_le_factorial n _
  have hconst : (2 : ℝ) * 66 * 64 * (n.factorial : ℝ) < 65 * 25 * 1 * (n : ℝ) ^ n := by
    rw [mul_one]; exact_mod_cast hfact_nat
  exact two_mul_eulerianNumber_lt_of_scaled_bounds zero_lt_one h66 hnum hconst hsq

/-- For `3 ≤ r ≤ n - 2`, `2 * A(n, 3 * r - 2) < A(n, r - 1) * (A(n, r - 1) - 1)`
(Lawrence–Sawin, Lemma C.4). -/
theorem two_mul_eulerianNumber_lt_mul_sub_one {n r : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n - 2) :
    2 * eulerianNumber n (3 * r - 2) <
      eulerianNumber n (r - 1) * (eulerianNumber n (r - 1) - 1) := by
  have hn5 : 5 ≤ n := by omega
  have h66 : 66 ≤ eulerianNumber n (r - 1) := eulerianNumber_ge_66_of_three_le hr hrn
  -- First handle the vanishing range `n ≤ 3 * r - 2`.
  rcases le_or_gt n (3 * r - 2) with hzero | hlt
  · rw [eulerianNumber_eq_zero_of_le (by omega) hzero, mul_zero]
    exact Nat.mul_pos (by omega) (by omega)
  -- For `5 ≤ n ≤ 20`, verify directly via the computable row table `eulerianRec`.
  · rcases lt_or_ge n 21 with hn20 | hn21
    · have hcheck : ∀ m ∈ Finset.Icc 5 20, ∀ s ∈ Finset.Icc 3 (m - 2),
          2 * eulerianRec m (3 * s - 2) <
            eulerianRec m (s - 1) * (eulerianRec m (s - 1) - 1) := by
        decide
      have := hcheck n (Finset.mem_Icc.mpr ⟨hn5, by omega⟩) r (Finset.mem_Icc.mpr ⟨hr, hrn⟩)
      simpa only [eulerianNumber_eq_eulerianRec] using this
    -- For `n ≥ 21`, split at `r = n / (log (n + 1) + 1)`: small `r` bounds
    -- `A(n, 3r - 2) ≤ (3r - 1)^n`, while large `r` uses `r₀ = ⌊√(n - 1)⌋ + 1` and `n!`.
    · rcases lt_or_ge (r : ℝ) ((n : ℝ) / (Real.log ((n : ℝ) + 1) + 1)) with hsmall | hlarge
      · exact two_mul_eulerianNumber_lt_of_small_r hn21 hr h66 hsmall
      · exact two_mul_eulerianNumber_lt_of_large_r hn21 hlt h66 hlarge

end TauCeti
