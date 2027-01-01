/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Parameter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Fin.ArithmeticProgression
import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Interlace

/-!
# Interlacing of the doubled parameters at the middle of the last path

At the node `(m, m)` with offset `0` of the two theta-lift grids (`enlarged = false` and
`enlarged = true`), the doubled grid parameters are `gridParam false k κ g m t 0 m m` and
`-gridParam true k κ g m t 0 m m`. When `k` is positive and even, `0 < t ≤ 2 g`, and
`k ≤ 2 κ + 4 g`, these two parameters interlace: for every integer `x`, the number of entries of
`-gridParam true` strictly above `x` is at least that of `gridParam false` and exceeds it by at
most `1` (`TauCeti.ThetaLift.card_filter_lt_gridParam_le_and_le_add_one`).

For admissible data, `-gridParam true k κ g m t 0 m m` is the doubled Harish-Chandra parameter of
the `enlarged = true` last-path weight at `(m, m)`, while `gridParam false k κ g m t 0 m m` is the
negative of the doubled Harish-Chandra parameter of the `enlarged = false` weight (the doubled
Harish-Chandra parameter of its dual). This interlacing is the arithmetic input to the branching
pairing between the Weyl modules at the middle of the last path of the two grids.

## Main results

* `TauCeti.ThetaLift.card_filter_lt_gridParam_le_and_le_add_one`: for positive even `k`,
  `0 < t ≤ 2 g`, and `k ≤ 2 κ + 4 g`, the doubled grid parameters
  `gridParam false k κ g m t 0 m m` and `-gridParam true k κ g m t 0 m m` interlace in upper tail
  counts.

## Attribution

Adapted from `New.Data.max_min_succ_sub_max_min_mem_Icc` and `New.Data.gridParam_interlace` in
`src/New/UpperBound/Objects/Parameters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
parameters are `TauCeti.ThetaLift.gridParam` for arbitrary `k κ g m t` satisfying the sharp
inequalities `0 < k`, `Even k`, `0 < t ≤ 2 g`, and `k ≤ 2 κ + 4 g`.
-/

public section

open Finset TauCeti.OneSidedBound

namespace TauCeti.ThetaLift

/-- The number of entries strictly above `x` of the negated falling step-`2` block
`-(A + n - 1 - 2 b)` (`b < n`) is `⌊(-A + n - x) / 2⌋` clamped to `[0, n]`. -/
private theorem sum_ite_lt_neg_sub_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < -(A + (n : ℤ) - 1 - 2 * (b : ℤ)) then (1 : ℤ) else 0) =
      max 0 (min (n : ℤ) ((-A + (n : ℤ) - x) / 2)) := by
  have h_eq (b : Fin n) :
      -(A + (n : ℤ) - 1 - 2 * (b : ℤ)) = (-A - (n : ℤ) + 1) + 2 * (b : ℤ) := by ring
  simp_rw [h_eq]
  rw [Fin.sum_ite_lt_add_mul (by norm_num : (0 : ℤ) < 2)]
  ring_nf

/-- Enlarging a centered step-`2` block of center `c` from length `n` to `n + 1` increases its
count of entries strictly above `x` by an amount bounded between the indicators `x < L` and
`x < U`, whenever `[c - n, c + n] ⊆ [L, U]`. -/
private theorem clamped_succ_sub_clamped_mem_Icc {x c n L U : ℤ} (hn : 0 ≤ n)
    (hL : L ≤ c - n) (hU : c + n ≤ U) :
    max 0 (min (n + 1) ((c + n + 1 - x) / 2)) - max 0 (min n ((c + n - x) / 2)) ∈
      Set.Icc (if x < L then (1 : ℤ) else 0) (if x < U then (1 : ℤ) else 0) := by
  grind

/-- Block-by-block count of entries of `gridParam false k κ g m t 0 m m` strictly above `x`. -/
private theorem sum_ite_lt_gridParam_false (k κ g m t : ℕ) (x : ℤ) :
    ∑ y : GridIndex false (k - 1 + m) t m m,
        (if x < gridParam false k κ g m t 0 m m y then (1 : ℤ) else 0) =
      ∑ n ∈ range (k - 1 + m), (if x < 2 * targetParameter k κ g n then (1 : ℤ) else 0) +
        ∑ l ∈ range m, max 0 (min (t : ℤ)
          ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - x) / 2)) +
        ∑ l ∈ range m, max 0 (min (t : ℤ)
          ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - x) / 2)) := by
  have h_even : Even (m + m) := ⟨m, rfl⟩
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [gridParam_apply, Nat.not_odd_iff_even.mpr h_even, and_false, ite_false, sub_zero,
    gridEntry_inl, gridEntry_inr_inl, gridEntry_inr_inr]
  simp only [Bool.toNat_false, add_zero, Nat.sub_zero, Nat.cast_zero, zero_add,
    Fin.sum_ite_lt_sub_mul (by norm_num : (0 : ℤ) < 2), ← add_assoc]
  have h_add (A : ℤ) : A + t - 1 + 2 - 1 - x = A + t - x := by ring
  simp_rw [h_add]
  rw [Fin.sum_univ_eq_sum_range
      (f := fun n ↦ if x < 2 * targetParameter k κ g n then (1 : ℤ) else 0),
    Fin.sum_univ_eq_sum_range
      (f := fun l ↦ max 0 (min (t : ℤ) ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - x) / 2))),
    Fin.sum_univ_eq_sum_range
      (f := fun l ↦ max 0 (min (t : ℤ) ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - x) / 2)))]
  simp only [add_zero]

/-- Block-by-block count of entries of `-gridParam true k κ g m t 0 m m` strictly above `x`. -/
private theorem sum_ite_lt_neg_gridParam_true (k κ g m t : ℕ) (x : ℤ) :
    ∑ y' : GridIndex true (k - 1 + m) t m m,
        (if x < -gridParam true k κ g m t 0 m m y' then (1 : ℤ) else 0) =
      ∑ n ∈ range (k - 1 + m + 1),
          (if x < -(2 * targetParameter k κ g n) - 1 then (1 : ℤ) else 0) +
        ∑ l ∈ range m, max 0 (min ((t : ℤ) + 1)
          ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t + 1 - x) / 2)) +
        ∑ l ∈ range m, max 0 (min ((t : ℤ) - 1)
          ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - 1 - x) / 2)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [gridParam_apply, Bool.true_eq_false, false_and, ite_false, sub_zero,
    gridEntry_inl, gridEntry_inr_inl, gridEntry_inr_inr]
  simp only [Bool.toNat_true, Nat.cast_one, zero_add, ← Fin.sum_univ_eq_sum_range]
  have h_base (n : Fin (k - 1 + m + 1)) :
      -(2 * targetParameter k κ g n + 1) = -(2 * targetParameter k κ g n) - 1 := by ring
  have h_inl (l : Fin m) :
      ∑ b : Fin (t + 1),
          (if x < -(2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + ((t + 1 : ℕ) : ℤ) - 1 - 2 * (b : ℤ))
            then (1 : ℤ) else 0) =
        max 0 (min ((t : ℤ) + 1) ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t + 1 - x) / 2)) := by
    rw [sum_ite_lt_neg_sub_two_mul]
    push_cast
    ring_nf
  have h_inr (l : Fin m) :
      ∑ b : Fin (t - 1),
          (if x < -(-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + ((t - 1 : ℕ) : ℤ) - 1 - 2 * (b : ℤ))
            then (1 : ℤ) else 0) =
        max 0 (min ((t : ℤ) - 1) ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - 1 - x) / 2)) := by
    rcases t with _ | t
    · simp
    · rw [sum_ite_lt_neg_sub_two_mul]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      ring_nf
  simp_rw [h_base, h_inl, h_inr, ← add_assoc]

/-- **Interlacing of the doubled grid parameters at `(m, m)`.** For positive even `k`,
`0 < t ≤ 2 g`, and `k ≤ 2 κ + 4 g`, the entries of `gridParam false k κ g m t 0 m m` and
`-gridParam true k κ g m t 0 m m` interlace: for every integer `x`, the number of entries of
`-gridParam true` strictly above `x` is at least that of `gridParam false` and exceeds it by at
most `1`. -/
theorem card_filter_lt_gridParam_le_and_le_add_one {k κ g m t : ℕ} (hk : 0 < k) (hke : Even k)
    (ht : 0 < t) (htg : t ≤ 2 * g) (hkg : k ≤ 2 * κ + 4 * g) (x : ℤ) :
    #{y : GridIndex false (k - 1 + m) t m m | x < gridParam false k κ g m t 0 m m y} ≤
        #{y' : GridIndex true (k - 1 + m) t m m | x < -gridParam true k κ g m t 0 m m y'} ∧
      #{y' : GridIndex true (k - 1 + m) t m m | x < -gridParam true k κ g m t 0 m m y'} ≤
        #{y : GridIndex false (k - 1 + m) t m m | x < gridParam false k κ g m t 0 m m y} + 1 := by
  let φ (y : ℤ) : ℤ := if x < y then 1 else 0
  let G (n y : ℤ) : ℤ := max 0 (min n ((y - x) / 2))
  let w (l : ℕ) : ℤ := (κ : ℤ) + (2 * (l : ℤ) + 3) * g
  let countY (j : ℕ) : ℤ :=
    ∑ n ∈ range (k - 1 + j), φ (2 * targetParameter k κ g n) +
      ∑ l ∈ range j, G t (2 * w l + t) +
      ∑ l ∈ range j, G t (-2 * w l + t)
  let countYTilde (j : ℕ) : ℤ :=
    ∑ n ∈ range (k - 1 + j + 1), φ (-(2 * targetParameter k κ g n) - 1) +
      ∑ l ∈ range j, G (t + 1) (-2 * w l + t + 1) +
      ∑ l ∈ range j, G (t - 1) (2 * w l + t - 1)
  have htg' : (t : ℤ) ≤ 2 * g := by exact_mod_cast htg
  have h_bound (j : ℕ) : countYTilde j - countY j ∈
      Set.Icc (φ (2 * targetParameter k κ g (k - 1 + j)))
        (φ (-(2 * targetParameter k κ g (k - 1 + j)) - 1)) := by
    induction j with
    | zero =>
      simpa only [countY, countYTilde, add_zero, range_zero, sum_empty, Nat.sub_add_cancel hk, φ]
        using sum_ite_targetParameter_sub_mem_Icc hk hke hkg x
    | succ j ih =>
      have h_down : G (t + 1) (-2 * w j + t + 1) - G t (-2 * w j + t) ∈
          Set.Icc (φ (2 * targetParameter k κ g (k - 1 + (j + 1))))
            (φ (2 * targetParameter k κ g (k - 1 + j))) :=
        clamped_succ_sub_clamped_mem_Icc (x := x) (c := -2 * w j) (n := t)
          (L := 2 * targetParameter k κ g (k - 1 + (j + 1)))
          (U := 2 * targetParameter k κ g (k - 1 + j)) (Nat.cast_nonneg t)
          (by rw [targetParameter_sub_one_add hk]; dsimp only [w]; push_cast; linarith only [htg'])
          (by rw [targetParameter_sub_one_add hk]; dsimp only [w]; linarith only [htg'])
      have h_up : G t (2 * w j + t) - G (t - 1) (2 * w j + t - 1) ∈
          Set.Icc (φ (-(2 * targetParameter k κ g (k - 1 + j)) - 1))
            (φ (-(2 * targetParameter k κ g (k - 1 + (j + 1))) - 1)) := by
        have h := clamped_succ_sub_clamped_mem_Icc (x := x) (c := 2 * w j) (n := (t : ℤ) - 1)
          (L := -(2 * targetParameter k κ g (k - 1 + j)) - 1)
          (U := -(2 * targetParameter k κ g (k - 1 + (j + 1))) - 1) (by omega)
          (by rw [targetParameter_sub_one_add hk]; dsimp only [w]; linarith only [htg'])
          (by rw [targetParameter_sub_one_add hk]; dsimp only [w]; push_cast; linarith only [htg'])
        convert h using 2 <;> dsimp only [G] <;> ring_nf
      simp only [countY, countYTilde, ← add_assoc, sum_range_succ, Set.mem_Icc] at ih h_down h_up ⊢
      omega
  have h_diff : ((#{y' : GridIndex true (k - 1 + m) t m m |
      x < -gridParam true k κ g m t 0 m m y'} : ℤ) -
      #{y : GridIndex false (k - 1 + m) t m m |
        x < gridParam false k κ g m t 0 m m y}) ∈ Set.Icc 0 1 := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      sum_ite_lt_neg_gridParam_true, sum_ite_lt_gridParam_false]
    exact Set.Icc_subset_Icc (by dsimp only [φ]; split_ifs <;> norm_num)
      (by dsimp only [φ]; split_ifs <;> norm_num) (h_bound m)
  rw [Set.mem_Icc] at h_diff
  omega

end TauCeti.ThetaLift
