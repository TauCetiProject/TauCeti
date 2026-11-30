/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetParameter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lowest compact weights at the base of the theta-lift grids

The base rows have a positive stem followed by an alternating tail. In decreasing
Harish-Chandra order, the correction `2ρ - 4ρ_c` for the doubled lowest `K`-type is the
difference of the ordinary and twice the compact signed root counts. It cancels the
stem and leaves a strictly decreasing sequence of negative weights in the tail. We compute
`4ρ_c - 2ρ` exactly
using the alternating prefix sums, including for the base with one additional coordinate.

The weight calculation concerns `New.Data.abs_targetParameter_sub_lowestKType_le_and_eq`
and `New.Data.exists_isSteep` in `New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open Finset

namespace TauCeti.OneSidedBound

/-- The signed prefix sum of a row with a positive stem and an alternating tail. -/
private theorem sum_range_base_signs (h j : ℕ) :
    (∑ a ∈ range j, (-1 : ℤ) ^ (a - h)) =
      ((min j h : ℕ) : ℤ) + (if Even (j - h) then 0 else 1) := by
  have hstem (b : ℕ) (hb : b ≤ h) : (∑ a ∈ range b, (-1 : ℤ) ^ (a - h)) = b := by
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℤ)) (by
      intro a ha
      rw [Nat.sub_eq_zero_of_le ((mem_range.mp ha).le.trans hb), pow_zero])]
    simp
  by_cases hj : j ≤ h
  · simp [hstem j hj, min_eq_left hj, Nat.sub_eq_zero_of_le hj]
  · have hj' : h ≤ j := by omega
    conv_lhs => rw [← Nat.add_sub_of_le hj', sum_range_add]
    rw [hstem h le_rfl, min_eq_right hj']
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [Nat.add_sub_cancel_left] using Fin.sum_neg_one_pow ℤ (j - h)

/-- The difference `4ρ_c - 2ρ` on an ordered row is the sign of the coordinate times the
signed count of entries after it minus the signed count before it. For a positive stem
of length `h` and an alternating tail of length `m + e`, with `m` even and `e ≤ 1`, this is
`h + e - 1 - 2i` on the stem and `(-1)^(i-h) * (e-h-1)` on the tail. -/
private theorem baseRow_signed_prefix_difference_eq {h m e i : ℕ} (hm : Even m) (he : e ≤ 1) :
    let s (a : ℕ) : ℤ := (-1) ^ (a - h)
    s i * ((∑ a ∈ range (h + m + e), s a) - (∑ a ∈ range (i + 1), s a) -
      (∑ a ∈ range i, s a)) =
      if i < h then (h : ℤ) + e - 1 - 2 * i else s i * ((e : ℤ) - h - 1) := by
  dsimp only
  rw [sum_range_succ, sum_range_base_signs, sum_range_base_signs]
  have hsize : h ≤ h + m + e := by omega
  have htail : h + m + e - h = m + e := by omega
  have heven : Even (m + e) ↔ e = 0 := by
    rw [Nat.even_iff] at hm ⊢
    omega
  rw [min_eq_right hsize, htail, if_congr heven rfl rfl]
  have he' : (if e = 0 then (0 : ℤ) else 1) = (e : ℤ) := by
    split <;> omega
  rw [he']
  by_cases hh : i < h
  · simp [hh, min_eq_left hh.le, Nat.sub_eq_zero_of_le hh.le]
    ring
  · rw [ite_eq_right hh, min_eq_right (by omega : h ≤ i)]
    by_cases ha : Even (i - h)
    · simp [ha]; ring
    · simp [ha, neg_one_pow_eq_ite]; ring

/-- In an ordered base row with a positive stem of length `h` and an alternating tail of
length `m + e`, compute `4ρ_c - 2ρ` from the counts of entries on either side of `i`.
The compact Weyl count uses only entries with the same sign as `i`. -/
theorem baseRow_weylCorrection_eq {h m e i : ℕ} (hm : Even m) (he : e ≤ 1)
    (hi : i < h + m + e) :
    let s (a : ℕ) : ℤ := (-1) ^ (a - h)
    let after := Ico (i + 1) (h + m + e)
    let before := range i
    2 * ((#(after.filter (fun a ↦ s a = s i)) : ℤ) - #(before.filter (fun a ↦ s a = s i))) -
      ((#after : ℤ) - #before) =
      if i < h then (h : ℤ) + e - 1 - 2 * i else s i * ((e : ℤ) - h - 1) := by
  intro s after before
  have hs (u : Finset ℕ) :
      2 * (#(u.filter (fun a ↦ s a = s i)) : ℤ) - #u = s i * ∑ a ∈ u, s a := by
    calc
      _ = ∑ a ∈ u, (2 * (if s a = s i then (1 : ℤ) else 0) - 1) := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
        simp
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        by_cases ha : Even (a - h) <;> by_cases hi' : Even (i - h) <;>
          simp [s, neg_one_pow_eq_ite, ha, hi']
  calc
    _ = (2 * (#(after.filter (fun a ↦ s a = s i)) : ℤ) - #after) -
        (2 * (#(before.filter (fun a ↦ s a = s i)) : ℤ) - #before) := by ring
    _ = s i * ((∑ a ∈ range (h + m + e), s a) - (∑ a ∈ range (i + 1), s a) -
        (∑ a ∈ range i, s a)) := by
      rw [hs after, hs before, ← mul_sub]
      simp only [after, before, sum_Ico_eq_sub _ (Nat.succ_le_of_lt hi)]
    _ = _ := baseRow_signed_prefix_difference_eq hm he

/-- The doubled lowest `K`-type of the base row vanishes on its positive stem. On the
alternating tail it decreases strictly and takes values in `[-6B, -2B]`, where `B = κ + g`
is the base lift weight. The condition `e ≤ 1` covers both the ordinary row (`e = 0`) and
the enlarged row (`e = 1`), whose doubled parameter is shifted by one. -/
theorem baseRow_lowestKType_properties {k κ g m e : ℕ} (hk : 0 < k) (hk₂ : Even k)
    (hm : Even m) (he : e ≤ 1) (hg : k < 2 * g) (hκ : (m + e) * g ≤ κ + g) :
    let h := k - 1
    let s (a : ℕ) : ℤ := (-1) ^ (a - h)
    let w (i : ℕ) : ℤ :=
      let after := Ico (i + 1) (h + m + e)
      let before := range i
      2 * targetParameter k κ g i + e -
        (2 * ((#(after.filter (fun a ↦ s a = s i)) : ℤ) - #(before.filter (fun a ↦ s a = s i))) -
          ((#after : ℤ) - #before))
    (∀ i < h, w i = 0) ∧
      StrictAnti (fun a : Fin (m + e) ↦ w (h + a)) ∧
      ∀ a : Fin (m + e), w (h + a) ∈ Set.Icc (-(6 * ((κ : ℤ) + g))) (-(2 * ((κ : ℤ) + g))) := by
  intro h s w
  have hformula (a : Fin (m + e)) :
      w (h + a) = -2 * (κ : ℤ) - 4 * ((a : ℕ) + 1 : ℤ) * g + e -
        (-1 : ℤ) ^ a.val * ((e : ℤ) - k) := by
    have heq := baseRow_weylCorrection_eq (h := h) (i := h + (a : ℕ)) hm he
      (Nat.add_lt_add_left a.isLt h |>.trans_eq (Nat.add_assoc h m e).symm)
    dsimp only [w, s]
    rw [heq, ite_eq_right (by omega), targetParameter_sub_one_add hk]
    simp only [Nat.add_sub_cancel_left]
    have hh : (e : ℤ) - (h : ℤ) - 1 = (e : ℤ) - k := by dsimp [h]; omega
    rw [hh]
    ring
  have hcorr (a : Fin (m + e)) :
      (-(k : ℤ) ≤ (-1 : ℤ) ^ a.val * ((e : ℤ) - k)) ∧
        ((-1 : ℤ) ^ a.val * ((e : ℤ) - k) ≤ k) := by
    rw [neg_one_pow_eq_ite]
    split <;> constructor <;> simp <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hc := baseRow_weylCorrection_eq hm he (i := i) (h := h) (by omega)
    dsimp only at hc
    rw [ite_eq_left hi] at hc
    dsimp only [w, s]
    rw [hc, targetParameter_of_succ_lt _ _ (by dsimp [h] at hi; omega)]
    rw [Nat.even_iff] at hk₂
    dsimp [h]
    omega
  · intro a b hab
    dsimp only
    rw [hformula a, hformula b]
    have hstep : (1 : ℤ) ≤ (b : ℕ) - (a : ℕ) := by have := Fin.lt_def.mp hab; omega
    have hmulg := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg (α := ℤ) g)
    nlinarith only [hmulg, (hcorr a).2, (hcorr b).1,
      show (k : ℤ) < 2 * g by exact_mod_cast hg]
  · intro a
    rw [hformula]
    have ha : ((a : ℕ) + 1 : ℤ) ≤ (m : ℤ) + e := by have := a.isLt; omega
    have hmul := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℤ) g)
    have hlow := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (a : ℕ) + 1)
      (Nat.cast_nonneg (α := ℤ) g)
    have hκ' : ((m : ℤ) + e) * g ≤ κ + g := by exact_mod_cast hκ
    have hg' : (k : ℤ) < 2 * g := by exact_mod_cast hg
    have he' : (e : ℤ) ≤ 1 := by exact_mod_cast he
    have hg'' : (k : ℤ) + 1 ≤ 2 * g := by omega
    exact ⟨by nlinarith only [hmul, hκ', hg', (hcorr a).2, Nat.cast_nonneg (α := ℤ) e],
      by nlinarith only [hlow, hg'', he', (hcorr a).1]⟩

end TauCeti.OneSidedBound
