/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.GridCenters
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Interlacing on the diagonal of the theta-lift grids

The reflected enlarged parameter and the ordinary parameter at the terminal diagonal node
interlace. Reflection swaps positive and negative block centers, so one negative block gains
an entry and one positive block loses an entry at each step. The two extreme stem entries
bound the resulting difference of counts.

The parameter convention and the induction bounded by the next stem entry and its reflection
(including the stem-only base case) follow `New.Data.gridParam_interlace` in
`grh/src/New/UpperBound/Objects/Parameters.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead102f663d5c7a407964a13dc0cf9d977207`. The proof here compares interleaved sums
instead of evaluating the counts by clamped floor formulas.
-/

public section

open Finset TauCeti.DiscreteSeries

namespace TauCeti.OneSidedBound

private theorem stem_base_interlace {f : ℤ → ℤ} (hf : Monotone f) {k : ℕ} (hk : 0 < k) {s : ℤ}
    (hs : s ≤ -(k : ℤ)) :
    (∑ i ∈ range (k - 1), f (-((k : ℤ) - 2 - 2 * i) - 1)) -
      (∑ i ∈ range (k - 1), f (k - 2 - 2 * i)) + f (-s - 1) ∈
      Set.Icc (f s) (f (-s - 1)) := by
  let a (i : ℕ) : ℤ := (k : ℤ) - 2 - 2 * i
  -- Reverse the reflected stem to pair its entries with those of the ordinary stem.
  have hrev : (∑ i ∈ range (k - 1), f (-(a i) - 1)) =
      ∑ i ∈ range (k - 1), f (a i - 1) := by
    rw [← sum_range_reflect (fun i ↦ f (a i - 1))]
    refine sum_congr rfl fun i hi ↦ congrArg f ?_
    have := mem_range.mp hi
    dsimp only [a]
    omega
  obtain ⟨hl, hu⟩ :=
    sum_range_add_bounds_of_interleaving (n := k - 1) (a := a) (b := fun i ↦ a i - 1) hf
      (fun i _ ↦ by omega) (fun i _ ↦ by dsimp only [a]; omega)
      (lo := s) (hi := -s - 1) (by dsimp only [a]; omega) (by dsimp only [a]; omega)
  simp only [← hrev, a, Set.mem_Icc] at hl hu ⊢
  omega

private theorem twice_targetParameter_tail {k : ℕ} (hk : 0 < k) (κ g i : ℕ) :
    2 * targetParameter k κ g (k - 1 + i) = 2 * (g : ℤ) - 2 * thetaGridCenter κ g i := by
  rw [targetParameter_sub_one_add hk]
  unfold thetaGridCenter
  ring

private theorem diagonal_step_bounds {f : ℤ → ℤ} (hf : Monotone f) {t g : ℕ}
    (ht : 0 < t) (htg : t ≤ 2 * g) (c : ℤ) :
    ((∑ y ∈ centeredBlock (-c) (t + 1), f y) - ∑ y ∈ centeredBlock (-c) t, f y ∈
      Set.Icc (f (-2 * c - 2 * g)) (f (-2 * c + 2 * g))) ∧
    ((∑ y ∈ centeredBlock c t, f y) - ∑ y ∈ centeredBlock c (t - 1), f y ∈
      Set.Icc (f (2 * c - 2 * g - 1)) (f (2 * c + 2 * g - 1))) := by
  have hdown := sum_centeredBlock_succ_sub_sum_centeredBlock_mem_Icc hf (-c) t
  have hup := sum_centeredBlock_succ_sub_sum_centeredBlock_mem_Icc hf c (t - 1)
  rw [Nat.sub_add_cancel ht] at hup
  exact ⟨Set.Icc_subset_Icc (hf (by omega)) (hf (by omega)) hdown,
    Set.Icc_subset_Icc (hf (by omega)) (hf (by omega)) hup⟩

private def diagonalSumDiff (k κ g t m : ℕ) (f : ℤ → ℤ) : ℤ :=
  (∑ i ∈ range (k - 1 + m + 1), f (-(2 * targetParameter k κ g i) - 1)) -
  (∑ i ∈ range (k - 1 + m), f (2 * targetParameter k κ g i)) +
  ∑ i ∈ range m,
    (((∑ y ∈ centeredBlock (-thetaGridCenter κ g i) (t + 1), f y) -
      ∑ y ∈ centeredBlock (-thetaGridCenter κ g i) t, f y) -
    ((∑ y ∈ centeredBlock (thetaGridCenter κ g i) t, f y) -
      ∑ y ∈ centeredBlock (thetaGridCenter κ g i) (t - 1), f y))

private theorem diagonalSumDiff_mem_Icc {k κ g t : ℕ} (hk : 0 < k) (he : Even k)
    (hκ : k ≤ 2 * (κ + 2 * g)) (ht : 0 < t) (htg : t ≤ 2 * g)
    {f : ℤ → ℤ} (hf : Monotone f) (m : ℕ) :
    diagonalSumDiff k κ g t m f ∈ Set.Icc
      (f (2 * targetParameter k κ g (k - 1 + m)))
      (f (-(2 * targetParameter k κ g (k - 1 + m)) - 1)) := by
  induction m with
  | zero =>
    simp only [diagonalSumDiff, add_zero, sum_range_zero, sum_range_succ _ (k - 1)]
    have hstem (i : ℕ) (hi : i ∈ range (k - 1)) :
        2 * targetParameter k κ g i = (k : ℤ) - 2 - 2 * i := by
      rw [targetParameter_of_succ_lt _ _ (by have := mem_range.mp hi; omega)]
      obtain ⟨j, hj⟩ := he
      omega
    rw [sum_congr rfl (fun i hi ↦ congrArg (fun z ↦ f (-z - 1)) (hstem i hi)),
      sum_congr rfl (fun i hi ↦ congrArg f (hstem i hi))]
    have hs : 2 * targetParameter k κ g (k - 1) ≤ -(k : ℤ) := by
      have h := twice_targetParameter_tail hk κ g 0
      simp only [add_zero, thetaGridCenter, Nat.cast_zero, mul_zero, zero_add] at h
      omega
    have hbase := stem_base_interlace hf hk hs
    simp only [Set.mem_Icc] at hbase ⊢
    omega
  | succ m ih =>
    have hp := twice_targetParameter_tail hk κ g m
    have hq := twice_targetParameter_tail hk κ g (m + 1)
    rw [thetaGridCenter_succ] at hq
    have hdown₁ : -2 * thetaGridCenter κ g m - 2 * g =
        2 * targetParameter k κ g (k - 1 + (m + 1)) := by omega
    have hdown₂ : -2 * thetaGridCenter κ g m + 2 * g =
        2 * targetParameter k κ g (k - 1 + m) := by omega
    obtain ⟨hd, hu⟩ := diagonal_step_bounds hf ht htg (thetaGridCenter κ g m)
    rw [hdown₁, hdown₂] at hd
    have hup₁ : 2 * thetaGridCenter κ g m - 2 * g - 1 =
        -(2 * targetParameter k κ g (k - 1 + m)) - 1 := by omega
    have hup₂ : 2 * thetaGridCenter κ g m + 2 * g - 1 =
        -(2 * targetParameter k κ g (k - 1 + (m + 1))) - 1 := by omega
    rw [hup₁, hup₂] at hu
    rw [diagonalSumDiff] at ih ⊢
    simp only [← Nat.add_assoc, sum_range_succ, Set.mem_Icc] at ih hd hu ⊢
    omega

/-- At a terminal diagonal node of the theta-lift grids, the reflected enlarged parameter
interlaces the ordinary parameter. For every threshold `x`, the number of doubled entries
strictly above it in the reflected enlarged parameter, minus the number in the ordinary
parameter, is either zero or one. The `2m` selected centers give no lowering at this node. -/
theorem thetaGrid_diagonal_interlaces {k κ g m t : ℕ} (hk : 0 < k) (he : Even k)
    (hκ : k ≤ 2 * (κ + 2 * g)) (ht : 0 < t) (htg : t < 2 * g) (x : ℤ) :
    (#{y ∈ (thetaGridCenterSystem k κ g m t true).entries univ | x < -y} : ℤ) -
      #{y ∈ (thetaGridCenterSystem k κ g m t false).entries univ | x < y} ∈ Set.Icc (0 : ℤ) 1 := by
  let f := (Set.Ioi x).indicator (fun _ ↦ (1 : ℤ))
  have hf : Monotone f := by
    intro a b hab
    have h := Set.indicator_le_indicator_apply_of_subset (Set.Iio_subset_Iio hab)
      (f := fun _ ↦ (1 : ℤ)) (a := x) zero_le_one
    simpa only [f, Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio] using h
  have h₀ (y : ℤ) : 0 ≤ f y := Set.indicator_apply_nonneg (fun _ ↦ zero_le_one)
  have h₁ (y : ℤ) : f y ≤ 1 := Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  have h := Set.Icc_subset_Icc (h₀ _) (h₁ _) (diagonalSumDiff_mem_Icc hk he hκ ht htg.le hf m)
  have hsize : k ≤ k / 2 + κ + 2 * g := by omega
  have hreflect (c : ℤ) (n : ℕ) :
      (∑ y ∈ centeredBlock c n, f (-y)) = ∑ y ∈ centeredBlock (-c) n, f y := by
    rw [← image_neg_centeredBlock, sum_image (fun _ _ _ _ h ↦ neg_injective h)]
  have hite (y : ℤ) : (if x < y then (1 : ℤ) else 0) = f y := by
    simp only [f, Set.indicator_apply, Set.mem_Ioi]
  rw [natCast_card_filter, natCast_card_filter]
  simp only [hite]
  rw [sum_thetaGridCenterSystem_entries htg hsize, sum_thetaGridCenterSystem_entries htg hsize]
  have hneg (a : ℤ) : -(a + 1) = -a - 1 := by omega
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, add_zero, Nat.sub_zero,
    hreflect, neg_neg, hneg, Set.mem_Icc]
  simp only [diagonalSumDiff, sum_sub_distrib, Set.mem_Icc] at h
  omega

end TauCeti.OneSidedBound
