/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Parameter.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interlacing of the doubled parameters at the middle of the last path

At the node `(m, m)` with offset `0` of the two theta-lift grids (`enlarged = false` and
`enlarged = true`), the doubled Harish-Chandra parameters are `gridParam false k κ g m t 0 m m`
and `-gridParam true k κ g m t 0 m m`. When `k` is positive and even, `0 < t ≤ 2 g`, and
`k ≤ 2 κ + 4 g`, these two parameters interlace: for every integer `x`, the number of entries of
`-gridParam true` strictly above `x` minus the number of entries of `gridParam false` strictly
above `x` is `0` or `1` (`TauCeti.ThetaLift.card_filter_lt_neg_gridParam_sub_mem_Icc`).

This interlacing is the arithmetic input to the branching pairing between the Weyl modules at the
middle of the last path of the two grids.

## Main results

* `TauCeti.ThetaLift.card_filter_lt_neg_gridParam_sub_mem_Icc`: for positive even `k`,
  `0 < t ≤ 2 g`, and `k ≤ 2 κ + 4 g`, the doubled parameters `-gridParam true k κ g m t 0 m m`
  and `gridParam false k κ g m t 0 m m` interlace.

## Attribution

Adapted from `New.Data.sum_ite_lt_sub_two_mul`, `New.Data.sum_ite_lt_add_two_mul`,
`New.Data.max_min_succ_sub_max_min_mem_Icc`, `New.Data.sum_ite_targetParameter_sub_sum_ite_mem_Icc`
and `New.Data.gridParam_interlace` in `src/New/UpperBound/Objects/Parameters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
parameters are `TauCeti.ThetaLift.gridParam` for arbitrary `k κ g m t` satisfying the sharp
inequalities `0 < k`, `Even k`, `0 < t ≤ 2 g`, and `k ≤ 2 κ + 4 g`.
-/

public section

open Finset TauCeti.OneSidedBound

namespace TauCeti.ThetaLift

/-- The number of entries strictly above `x` of the falling step-`2` block
`A, A - 2, …, A - 2 (n - 1)` is `⌊(A + 1 - x) / 2⌋` clamped to `[0, n]`. -/
private theorem sum_ite_lt_sub_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A - 2 * (b : ℤ) then (1 : ℤ) else 0) =
      max 0 (min (n : ℤ) ((A + 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- The number of entries strictly above `x` of the rising step-`2` block
`A, A + 2, …, A + 2 (n - 1)` is `⌊(A + 2 n - 1 - x) / 2⌋` clamped to `[0, n]`. -/
private theorem sum_ite_lt_add_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A + 2 * (b : ℤ) then (1 : ℤ) else 0) =
      max 0 (min (n : ℤ) ((A + 2 * (n : ℤ) - 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- The base case `m = 0` of `card_filter_lt_neg_gridParam_sub_mem_Icc`: comparing the first `k`
entries of `-(2 ς_n) - 1` against the first `k - 1` entries of `2 ς_n` yields a difference
bounded between the indicators of `x < 2 ς_{k - 1}` and `x < -(2 ς_{k - 1}) - 1`. -/
private theorem sum_ite_targetParameter_sub_mem_Icc {k κ g : ℕ} (hk : 0 < k) (hke : Even k)
    (hkg : k ≤ 2 * κ + 4 * g) (x : ℤ) :
    ∑ n ∈ range k, (if x < -(2 * targetParameter k κ g n) - 1 then (1 : ℤ) else 0) -
        ∑ n ∈ range (k - 1), (if x < 2 * targetParameter k κ g n then (1 : ℤ) else 0) ∈
      Set.Icc (if x < 2 * targetParameter k κ g (k - 1) then (1 : ℤ) else 0)
        (if x < -(2 * targetParameter k κ g (k - 1)) - 1 then 1 else 0) := by
  have hk₂ : k % 2 = 0 := Nat.even_iff.mp hke
  have h_falling (n : Fin (k - 1)) : 2 * targetParameter k κ g n = (k : ℤ) - 2 - 2 * n := by
    rw [targetParameter_of_succ_lt _ _ (by omega)]
    omega
  have h_rising (n : Fin (k - 1)) :
      -(2 * targetParameter k κ g n) - 1 = 1 - (k : ℤ) + 2 * n := by
    rw [h_falling n]
    ring
  have h_next : targetParameter k κ g (k - 1) = (g : ℤ) - (κ + 3 * g) := by
    have h0 := targetParameter_sub_one_add hk κ g 0
    rw [add_zero] at h0
    rw [h0]
    push_cast
    ring
  have h_range : range k = range (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
  rw [h_range, sum_range_succ, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    Set.mem_Icc]
  simp_rw [h_rising, h_falling, sum_ite_lt_sub_two_mul, sum_ite_lt_add_two_mul, h_next]
  omega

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
    sum_ite_lt_sub_two_mul, sub_add_cancel, ← add_assoc]
  rw [Fin.sum_univ_eq_sum_range
      (f := fun n ↦ if x < 2 * targetParameter k κ g n then (1 : ℤ) else 0),
    Fin.sum_univ_eq_sum_range
      (f := fun l ↦ max 0 (min (t : ℤ) ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - x) / 2))),
    Fin.sum_univ_eq_sum_range
      (f := fun l ↦ max 0 (min (t : ℤ) ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - x) / 2)))]
  simp only [add_zero]

/-- Block-by-block count of entries of `-gridParam true k κ g m t 0 m m` strictly above `x`. -/
private theorem sum_ite_lt_neg_gridParam_true {t : ℕ} (ht : 0 < t) (k κ g m : ℕ) (x : ℤ) :
    ∑ y' : GridIndex true (k - 1 + m) t m m,
        (if x < -gridParam true k κ g m t 0 m m y' then (1 : ℤ) else 0) =
      ∑ n ∈ range (k - 1 + m + 1),
          (if x < -(2 * targetParameter k κ g n) - 1 then (1 : ℤ) else 0) +
        ∑ l ∈ range m, max 0 (min ((t : ℤ) + 1)
          ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t + 1 - x) / 2)) +
        ∑ l ∈ range m, max 0 (min ((t : ℤ) - 1)
          ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - 1 - x) / 2)) := by
  have ht' : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Nat.cast_pred ht
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [gridParam_apply, Bool.true_eq_false, false_and, ite_false, sub_zero,
    gridEntry_inl, gridEntry_inr_inl, gridEntry_inr_inr]
  simp only [Bool.toNat_true, Nat.cast_one, Nat.cast_add, ht', zero_add,
    ← Fin.sum_univ_eq_sum_range]
  have h_base (n : Fin (k - 1 + m + 1)) :
      -(2 * targetParameter k κ g n + 1) = -(2 * targetParameter k κ g n) - 1 := by ring
  have h_inl (l : Fin m) :
      ∑ b : Fin (t + 1),
          (if x < -(2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + ((t : ℤ) + 1) - 1 - 2 * (b : ℤ))
            then (1 : ℤ) else 0) =
        max 0 (min ((t : ℤ) + 1) ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t + 1 - x) / 2)) := by
    have h_eq (b : Fin (t + 1)) :
        -(2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + ((t : ℤ) + 1) - 1 - 2 * (b : ℤ)) =
          (-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) - t) + 2 * (b : ℤ) := by ring
    simp_rw [h_eq]
    rw [sum_ite_lt_add_two_mul]
    push_cast
    ring_nf
  have h_inr (l : Fin m) :
      ∑ b : Fin (t - 1),
          (if x < -(-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + ((t : ℤ) - 1) - 1 - 2 * (b : ℤ))
            then (1 : ℤ) else 0) =
        max 0 (min ((t : ℤ) - 1) ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + t - 1 - x) / 2)) := by
    have h_eq (b : Fin (t - 1)) :
        -(-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + ((t : ℤ) - 1) - 1 - 2 * (b : ℤ)) =
          (2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) - t + 2) + 2 * (b : ℤ) := by ring
    simp_rw [h_eq]
    rw [sum_ite_lt_add_two_mul, ht']
    ring_nf
  simp_rw [h_base, h_inl, h_inr, ← add_assoc]

/-- **Interlacing of the doubled parameters at `(m, m)`.** For positive even `k`, `0 < t ≤ 2 g`,
and `k ≤ 2 κ + 4 g`, the entries of `-gridParam true k κ g m t 0 m m` and
`gridParam false k κ g m t 0 m m` interlace: for every integer `x`, the number of entries of the
first strictly above `x` minus that of the second is `0` or `1`. -/
theorem card_filter_lt_neg_gridParam_sub_mem_Icc {k κ g m t : ℕ} (hk : 0 < k) (hke : Even k)
    (ht : 0 < t) (htg : t ≤ 2 * g) (hkg : k ≤ 2 * κ + 4 * g) (x : ℤ) :
    (#(Finset.univ.filter fun y' : GridIndex true (k - 1 + m) t m m ↦
        x < -gridParam true k κ g m t 0 m m y') -
      #(Finset.univ.filter fun y : GridIndex false (k - 1 + m) t m m ↦
        x < gridParam false k κ g m t 0 m m y) : ℤ) ∈ Set.Icc 0 1 := by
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
      have h_down :
          G (t + 1) (-2 * w j + t + 1) - G t (-2 * w j + t) ∈
            Set.Icc (φ (2 * targetParameter k κ g (k - 1 + (j + 1))))
              (φ (2 * targetParameter k κ g (k - 1 + j))) := by
        rw [targetParameter_sub_one_add hk, targetParameter_sub_one_add hk]
        have : 2 * ((g : ℤ) - (κ + (2 * (↑(j + 1) + 1) + 1) * g)) ≤ -2 * w j - t := by
          dsimp only [w]; push_cast; linarith only [htg']
        have : -2 * w j + t ≤ 2 * ((g : ℤ) - (κ + (2 * ((j : ℤ) + 1) + 1) * g)) := by
          dsimp only [w]; linarith only [htg']
        grind
      have h_up :
          G t (2 * w j + t) - G (t - 1) (2 * w j + t - 1) ∈
            Set.Icc (φ (-(2 * targetParameter k κ g (k - 1 + j)) - 1))
              (φ (-(2 * targetParameter k κ g (k - 1 + (j + 1))) - 1)) := by
        rw [targetParameter_sub_one_add hk, targetParameter_sub_one_add hk]
        have : -(2 * ((g : ℤ) - (κ + (2 * ((j : ℤ) + 1) + 1) * g))) - 1 ≤
            2 * w j - ((t : ℤ) - 1) := by
          dsimp only [w]; linarith only [htg']
        have : 2 * w j + ((t : ℤ) - 1) ≤
            -(2 * ((g : ℤ) - (κ + (2 * (↑(j + 1) + 1) + 1) * g))) - 1 := by
          dsimp only [w]; push_cast; linarith only [htg']
        grind
      simp only [countY, countYTilde, ← add_assoc, sum_range_succ, Set.mem_Icc] at ih h_down h_up ⊢
      omega
  have h_card :
      (#(Finset.univ.filter fun y' : GridIndex true (k - 1 + m) t m m ↦
          x < -gridParam true k κ g m t 0 m m y') -
        #(Finset.univ.filter fun y : GridIndex false (k - 1 + m) t m m ↦
          x < gridParam false k κ g m t 0 m m y) : ℤ) =
        countYTilde m - countY m := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      sum_ite_lt_neg_gridParam_true ht, sum_ite_lt_gridParam_false, countYTilde, countY, φ, G, w]
  rw [h_card]
  exact Set.Icc_subset_Icc (by dsimp only [φ]; split_ifs <;> norm_num)
    (by dsimp only [φ]; split_ifs <;> norm_num) (h_bound m)

end TauCeti.ThetaLift
