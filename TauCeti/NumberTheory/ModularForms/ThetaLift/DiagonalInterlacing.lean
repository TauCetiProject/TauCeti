/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sum
public import TauCeti.NumberTheory.ModularForms.ThetaLift.GridCenters
import TauCeti.RepresentationTheory.DiscreteSeries.CenteredBlockSum
import TauCeti.RepresentationTheory.DiscreteSeries.EntrySum
import TauCeti.Algebra.BigOperators.Finset.Interleave
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Interlacing on the diagonal of the theta-lift grids

The reflected enlarged parameter and the ordinary parameter at the terminal diagonal node
interlace. Reflection swaps positive and negative block centers, so one negative block gains
an entry and one positive block loses an entry at each step. The two extreme stem entries
bound the resulting difference of counts.

The parameter convention is that of `New.Data.gridParam_interlace` in
`grh/src/New/UpperBound/Objects/Parameters.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`.
-/

public section

open Finset TauCeti.DiscreteSeries

namespace TauCeti.OneSidedBound

private def above (x y : ℤ) : ℤ := if x < y then 1 else 0

private theorem monotone_above (x : ℤ) : Monotone (above x) := by
  intro a b hab
  unfold above
  split <;> split <;> omega

private theorem above_nonneg (x y : ℤ) : 0 ≤ above x y := by
  simp only [above]
  split <;> omega

private theorem above_le_one (x y : ℤ) : above x y ≤ 1 := by
  simp only [above]
  split <;> omega

private theorem stem_base_interlace {k : ℕ} (hk : 0 < k) {s x : ℤ}
    (hs : s ≤ -(k : ℤ)) :
    (∑ i ∈ range (k - 1),
      (above x (-(k : ℤ) + 1 + 2 * i) - above x (k - 2 - 2 * i))) + above x (-s - 1) ∈
      Set.Icc (above x s) (above x (-s - 1)) := by
  let A (i : ℕ) : ℤ := (k : ℤ) - 2 - 2 * i
  have hrev : (∑ i ∈ range (k - 1), above x (-(k : ℤ) + 1 + 2 * i)) =
      ∑ i ∈ range (k - 1), above x (A i - 1) := by
    rw [← sum_range_reflect (fun i ↦ above x (A i - 1))]
    refine sum_congr rfl fun i hi ↦ congrArg (above x) ?_
    have := mem_range.mp hi
    dsimp only [A]
    omega
  rw [sum_sub_distrib, hrev]
  -- Share the same local sequence in the goal and the sum comparisons below.
  change (_ - ∑ i ∈ range (k - 1), above x (A i)) + _ ∈ _
  have hd := sum_range_succ_sub_sum_range_mem_Icc (n := k - 1)
    (a := fun i ↦ above x (A i)) (b := fun i ↦ above x (A i - 1))
    (fun i _ ↦ monotone_above x (by omega)) (fun i _ ↦ monotone_above x (by dsimp [A]; omega))
  rw [sum_range_succ] at hd
  have hu : (∑ i ∈ range (k - 1), above x (A i - 1)) ≤
      ∑ i ∈ range (k - 1), above x (A i) :=
    sum_le_sum fun i _ ↦ monotone_above x (by omega)
  refine ⟨?_, by omega⟩
  by_cases hx : x < s
  · simp only [above, ite_eq_left hx, ite_eq_left (by omega : x < -s - 1)]
    have h (i : ℕ) (hi : i ∈ range (k - 1)) : x < A i - 1 := by
      have := mem_range.mp hi
      dsimp [A]
      omega
    rw [sum_congr rfl (fun i hi ↦ ite_eq_left (h i hi)),
      sum_congr rfl (fun i hi ↦ ite_eq_left (show x < A i from by have := h i hi; omega))]
    omega
  · by_cases hx' : x < -s - 1
    · rw [show above x s = 0 from ite_eq_right hx,
        show above x (-s - 1) = 1 from ite_eq_left hx']
      have hb := hd.2
      have := above_nonneg x (A (k - 1))
      have := above_le_one x (A 0)
      omega
    · simp only [above, ite_eq_right hx, ite_eq_right hx']
      have h (i : ℕ) : ¬ x < A i := by dsimp [A]; omega
      rw [sum_congr rfl (fun i _ ↦ ite_eq_right (show ¬ x < A i - 1 from by have := h i; omega)),
        sum_congr rfl (fun i _ ↦ ite_eq_right (h i))]
      simp

private def centerAt (κ g i : ℕ) : ℤ := (κ : ℤ) + (2 * (i : ℤ) + 3) * g

private theorem twice_targetParameter_tail {k : ℕ} (hk : 0 < k) (κ g i : ℕ) :
    2 * targetParameter k κ g (k - 1 + i) = 2 * (g : ℤ) - 2 * centerAt κ g i := by
  rw [targetParameter_sub_one_add hk]
  unfold centerAt
  ring

private theorem diagonal_step_bounds {t g : ℕ} (ht : 0 < t) (htg : t ≤ 2 * g)
    (x c : ℤ) :
    ((∑ y ∈ centeredBlock (-c) (t + 1), above x y) - ∑ y ∈ centeredBlock (-c) t, above x y ∈
      Set.Icc (above x (-2 * c - 2 * g)) (above x (-2 * c + 2 * g))) ∧
    ((∑ y ∈ centeredBlock c t, above x y) - ∑ y ∈ centeredBlock c (t - 1), above x y ∈
      Set.Icc (above x (2 * c - 2 * g - 1)) (above x (2 * c + 2 * g - 1))) := by
  have hdown := sum_centeredBlock_succ_sub_sum_centeredBlock_mem_Icc (monotone_above x) (-c) t
  have hup := sum_centeredBlock_succ_sub_sum_centeredBlock_mem_Icc (monotone_above x) c (t - 1)
  rw [Nat.sub_add_cancel ht] at hup
  exact ⟨⟨(monotone_above x (by omega)).trans hdown.1, hdown.2.trans (monotone_above x (by omega))⟩,
    ⟨(monotone_above x (by omega)).trans hup.1, hup.2.trans (monotone_above x (by omega))⟩⟩

private def diagonalCountDiff (k κ g t m : ℕ) (x : ℤ) : ℤ :=
  (∑ i ∈ range (k - 1 + m + 1), above x (-(2 * targetParameter k κ g i) - 1)) -
  (∑ i ∈ range (k - 1 + m), above x (2 * targetParameter k κ g i)) +
  ∑ i ∈ range m,
    (((∑ y ∈ centeredBlock (-centerAt κ g i) (t + 1), above x y) -
      ∑ y ∈ centeredBlock (-centerAt κ g i) t, above x y) -
    ((∑ y ∈ centeredBlock (centerAt κ g i) t, above x y) -
      ∑ y ∈ centeredBlock (centerAt κ g i) (t - 1), above x y))

private theorem diagonalCountDiff_mem_Icc {k κ g t : ℕ} (hk : 0 < k) (he : Even k)
    (hκ : k ≤ 2 * (κ + 2 * g)) (ht : 0 < t) (htg : t ≤ 2 * g) (x : ℤ) (m : ℕ) :
    diagonalCountDiff k κ g t m x ∈ Set.Icc
      (above x (2 * targetParameter k κ g (k - 1 + m)))
      (above x (-(2 * targetParameter k κ g (k - 1 + m)) - 1)) := by
  induction m with
  | zero =>
    simp only [diagonalCountDiff, add_zero, sum_range_zero, sum_range_succ _ (k - 1)]
    have hstem (i : ℕ) (hi : i ∈ range (k - 1)) :
        2 * targetParameter k κ g i = (k : ℤ) - 2 - 2 * i := by
      rw [targetParameter_of_succ_lt _ _ (by have := mem_range.mp hi; omega)]
      obtain ⟨j, hj⟩ := he
      omega
    rw [sum_congr rfl (fun i hi ↦ congrArg (fun z ↦ above x (-z - 1)) (hstem i hi)),
      sum_congr rfl (fun i hi ↦ congrArg (above x) (hstem i hi))]
    have hs : 2 * targetParameter k κ g (k - 1) ≤ -(k : ℤ) := by
      have h := twice_targetParameter_tail hk κ g 0
      simp only [add_zero, centerAt, Nat.cast_zero, mul_zero, zero_add] at h
      omega
    have hbase := stem_base_interlace hk (x := x) hs
    have hf (i : ℕ) : -(↑k - 2 - 2 * (i : ℤ)) - 1 = -(k : ℤ) + 1 + 2 * i := by omega
    simp only [hf, sum_sub_distrib] at hbase ⊢
    convert hbase using 1
    omega
  | succ m ih =>
    have hnext : centerAt κ g (m + 1) = centerAt κ g m + 2 * g := by
      simp only [centerAt, Nat.cast_succ]
      ring
    have hp := twice_targetParameter_tail hk κ g m
    have hq := twice_targetParameter_tail hk κ g (m + 1)
    rw [hnext] at hq
    have hdown₁ : -2 * centerAt κ g m - 2 * g = 2 * targetParameter k κ g (k - 1 + (m + 1)) := by
      omega
    have hdown₂ : -2 * centerAt κ g m + 2 * g = 2 * targetParameter k κ g (k - 1 + m) := by omega
    obtain ⟨hd, hu⟩ := diagonal_step_bounds ht htg x (centerAt κ g m)
    rw [hdown₁, hdown₂] at hd
    have hup₁ : 2 * centerAt κ g m - 2 * g - 1 = -(2 * targetParameter k κ g (k - 1 + m)) - 1 := by
      omega
    have hup₂ : 2 * centerAt κ g m + 2 * g - 1 =
        -(2 * targetParameter k κ g (k - 1 + (m + 1))) - 1 := by omega
    rw [hup₁, hup₂] at hu
    rw [diagonalCountDiff] at ih ⊢
    simp only [← Nat.add_assoc, sum_range_succ, Set.mem_Icc] at ih hd hu ⊢
    omega

private theorem diagonal_block_sums_interlace {k κ g t : ℕ} (hk : 0 < k) (he : Even k)
    (hκ : k ≤ 2 * (κ + 2 * g)) (ht : 0 < t) (htg : t ≤ 2 * g) (m : ℕ) (x : ℤ) :
    let f := fun y : ℤ ↦ if x < y then (1 : ℤ) else 0
    let c := fun i : ℕ ↦ (κ : ℤ) + (2 * (i : ℤ) + 3) * g
    let large := (∑ i ∈ range (k - 1 + m + 1), f (-(2 * targetParameter k κ g i) - 1)) +
      ∑ i ∈ range m, ((∑ y ∈ centeredBlock (-c i) (t + 1), f y) +
        ∑ y ∈ centeredBlock (c i) (t - 1), f y)
    let small := (∑ i ∈ range (k - 1 + m), f (2 * targetParameter k κ g i)) +
      ∑ i ∈ range m, ((∑ y ∈ centeredBlock (c i) t, f y) + ∑ y ∈ centeredBlock (-c i) t, f y)
    large - small ∈ Set.Icc (0 : ℤ) 1 := by
  have h := diagonalCountDiff_mem_Icc hk he hκ ht htg x m
  have h' : diagonalCountDiff k κ g t m x ∈ Set.Icc (0 : ℤ) 1 :=
    ⟨(above_nonneg _ _).trans h.1, h.2.trans (above_le_one _ _)⟩
  dsimp only
  simp only [diagonalCountDiff, sum_sub_distrib, sum_add_distrib, above, centerAt,
    Set.mem_Icc] at h' ⊢
  omega

private theorem sum_grid_entries {k κ g m t : ℕ} {enlarged : Bool} {h : ℕ}
    (hsep : (thetaGridCenterSystem k κ g m t enlarged).IsSeparated h)
    (hrow : StrictAnti (targetParameter k κ g)) (f : ℤ → ℤ) :
    ∑ y ∈ (thetaGridCenterSystem k κ g m t enlarged).entries univ, f y =
      (∑ i ∈ range (k - 1 + m + enlarged.toNat),
        f (2 * targetParameter k κ g i + (enlarged.toNat : ℤ))) +
      ((∑ i ∈ range m,
        ∑ y ∈ centeredBlock ((κ : ℤ) + (2 * (i : ℤ) + 3) * g) (t + enlarged.toNat), f y) +
      ∑ i ∈ range m,
        ∑ y ∈ centeredBlock (-((κ : ℤ) + (2 * (i : ℤ) + 3) * g)) (t - enlarged.toNat), f y) := by
  rw [hsep.sum_entries]
  have hstem : (thetaGridCenterSystem k κ g m t enlarged).stem =
      univ.image (fun i : Fin (k - 1 + m + enlarged.toNat) ↦
        2 * targetParameter k κ g i + (enlarged.toNat : ℤ)) := by
    ext y
    simp only [mem_thetaGridCenterSystem_stem, mem_image, mem_univ, true_and, eq_comm]
  rw [hstem, sum_image (by
    intro i _ j _ hij
    exact Fin.ext (hrow.injective (by simp only at hij; omega)))]
  simp only [Fintype.sum_sum_type, thetaGridCenterSystem_center_inl,
    thetaGridCenterSystem_center_inr, thetaGridCenterSystem_length_inl,
    thetaGridCenterSystem_length_inr]
  simp_rw [← Fin.sum_univ_eq_sum_range]

/-- At a terminal diagonal node of the theta-lift grids, the reflected enlarged parameter
interlaces the ordinary parameter. For every threshold `x`, the number of doubled entries
strictly above it in the reflected enlarged parameter, minus the number in the ordinary
parameter, is either zero or one. The parity assumptions are those of the doubled
Harish-Chandra parameters, and the `2m` selected centers give no lowering at this node. -/
theorem thetaGrid_diagonal_interlaces {k κ g m t : ℕ} (hk : 0 < k) (he : Even k)
    (hκ : k ≤ 2 * (κ + 2 * g)) (ht : Odd t) (htg : t < 2 * g) (hr : Odd (k - 1 + m)) (x : ℤ) :
    (#{y ∈ (thetaGridCenterSystem k κ g m t true).entries univ | x < -y} : ℤ) -
      #{y ∈ (thetaGridCenterSystem k κ g m t false).entries univ | x < y} ∈ Set.Icc (0 : ℤ) 1 := by
  have hrow : StrictAnti (targetParameter k κ g) :=
    strictAnti_targetParameter_iff.mpr ⟨by omega, fun _ ↦ by omega⟩
  have hsize : k ≤ k / 2 + κ + 2 * g := by omega
  have h₀ := isSeparated_thetaGridCenterSystem (enlarged := false) ht htg hr hsize
  have h₁ := isSeparated_thetaGridCenterSystem (enlarged := true) ht htg hr hsize
  have hreflect (c : ℤ) (n : ℕ) :
      (∑ y ∈ centeredBlock c n, above x (-y)) = ∑ y ∈ centeredBlock (-c) n, above x y := by
    rw [← image_neg_centeredBlock, sum_image (fun _ _ _ _ h ↦ neg_injective h)]
  have hcount (S : Finset ℤ) (u : ℤ → ℤ) :
      (#{y ∈ S | x < u y} : ℤ) = ∑ y ∈ S, above x (u y) := by
    exact natCast_card_filter _ _
  rw [hcount _ Neg.neg, hcount _ (fun y : ℤ ↦ y), sum_grid_entries h₀ hrow,
    sum_grid_entries h₁ hrow]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
    add_zero, Nat.sub_zero, hreflect, neg_neg]
  have ht₀ : 0 < t := by obtain ⟨j, hj⟩ := ht; omega
  have h := diagonal_block_sums_interlace hk he hκ ht₀ htg.le m x
  dsimp only at h
  have hneg (a : ℤ) : -(a + 1) = -a - 1 := by omega
  simp only [above, hneg, sum_add_distrib, Set.mem_Icc] at h ⊢
  omega

end TauCeti.OneSidedBound
