/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Signature
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Parameter
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Steep
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lowest compact weights at the base of the theta-lift grids

At offset and stage zero, `gridBaseSign` gives the base rows a positive stem followed by
an alternating tail. In decreasing Harish-Chandra order, the correction `2ρ - 4ρ_c` for the
doubled lowest `K`-type is the difference of the ordinary and twice the compact signed root
counts. We compute it using alternating prefix sums, including for the base with one additional
coordinate. For even `k` and `m` with `0 < k` and `e ≤ 1`, and under the scale bounds
`k < 2g` and `(m + e)g ≤ κ + g`, the doubled lowest `K`-type vanishes on the stem and decreases
strictly on the tail, where its values lie in `[-6(κ + g), -2(κ + g)]`.
Hence the base row is steep in the sense of `TauCeti.DiscreteSeries.IsSteep` for `B = κ + g`
(`TauCeti.OneSidedBound.isSteep_baseRow`).

The weight calculation concerns `New.Data.abs_targetParameter_sub_lowestKType_le_and_eq`
and `New.Data.exists_isSteep` in `New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open Finset TauCeti.ThetaLift

namespace TauCeti.OneSidedBound

/-- At offset and stage zero, the base sign alternates after the stem of length `h`. -/
private theorem coe_gridBaseSign_succ_zero_zero (h i : ℕ) :
    (gridBaseSign (h + 1) 0 0 i : ℤ) = (-1 : ℤ) ^ (i - h) := by
  rw [gridBaseSign_def, Nat.add_sub_add_right, Nat.zero_add, Nat.min_zero, Nat.add_zero,
    neg_one_pow_eq_ite]
  by_cases hi : Even (i - h)
  · simp [hi, Nat.not_odd_iff_even.mpr hi]
  · simp [hi, Nat.not_even_iff_odd.mp hi]

/-- For `0 < k`, the base sign at offset and stage zero alternates after the stem of
length `k - 1`. -/
private theorem coe_gridBaseSign_zero_zero {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (gridBaseSign k 0 0 i : ℤ) = (-1 : ℤ) ^ (i - (k - 1)) := by
  rw [← coe_gridBaseSign_succ_zero_zero, Nat.sub_add_cancel hk]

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
    simpa only [Nat.add_sub_cancel_left] using neg_one_geom_sum (R := ℤ) (n := j - h)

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
  · simp only [ite_eq_left hh, min_eq_left hh.le, Nat.sub_eq_zero_of_le hh.le,
      pow_zero, ite_eq_left (by decide : Even (0 : ℕ))]
    ring
  · rw [ite_eq_right hh, min_eq_right (by omega : h ≤ i)]
    by_cases ha : Even (i - h)
    · rw [ha.neg_one_pow, ite_eq_left ha]
      ring
    · rw [(Nat.not_even_iff_odd.mp ha).neg_one_pow, ite_eq_right ha]
      ring

/-- In an ordered base row with a positive stem of length `h` and an alternating tail of
length `m + e`, the correction `2ρ - 4ρ_c` is `2i + 1 - h - e` on the stem and the
coordinate sign times `h + 1 - e` on the tail. -/
theorem twoRhoOn_sub_two_mul_twoRhoOn_baseRow {h m e : ℕ} (hm : Even m) (he : e ≤ 1)
    {l : Fin (h + m + e) → ℤ} (hl : StrictAnti l) (i : Fin (h + m + e)) :
    twoRhoOn l (fun _ _ ↦ True) i -
        2 * twoRhoOn l (fun a b ↦ gridBaseSign (h + 1) 0 0 a = gridBaseSign (h + 1) 0 0 b) i =
      if (i : ℕ) < h then 2 * (i.val : ℤ) + 1 - h - e
      else (gridBaseSign (h + 1) 0 0 i : ℤ) * ((h : ℤ) + 1 - e) := by
  let s := gridBaseSign (h + 1) 0 0
  have hcard (u : Finset (Fin (h + m + e))) :
      2 * (#(u.filter (fun a ↦ s i = s a.val)) : ℤ) - #u =
        (s i : ℤ) * ∑ a ∈ u, (s a : ℤ) := by
    calc
      _ = ∑ a ∈ u, (2 * (if s i = s a then (1 : ℤ) else 0) - 1) := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
        simp
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        simp only [← Units.val_inj, s, coe_gridBaseSign_succ_zero_zero, neg_one_pow_eq_ite]
        by_cases ha : Even (a.val - h) <;> by_cases hi : Even (i.val - h) <;> simp [ha, hi]
  have hafter : (Ioi i).map Fin.valEmbedding = Ico (i.val + 1) (h + m + e) := by
    rw [Fin.map_valEmbedding_Ioi]
    ext a
    simp only [mem_Ioo, mem_Ico, Nat.succ_le_iff]
  have hbefore : (Iio i).map Fin.valEmbedding = range i := by
    rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
  have hsumAfter :
      (∑ a ∈ Ioi i, (s a : ℤ)) = ∑ a ∈ Ico (i.val + 1) (h + m + e), (s a : ℤ) := by
    simpa only [hafter, Fin.valEmbedding_apply] using
      (sum_map (Ioi i) Fin.valEmbedding (fun a ↦ (s a : ℤ))).symm
  have hsumBefore : (∑ a ∈ Iio i, (s a : ℤ)) = ∑ a ∈ range i, (s a : ℤ) := by
    simpa only [hbefore, Fin.valEmbedding_apply] using
      (sum_map (Iio i) Fin.valEmbedding (fun a ↦ (s a : ℤ))).symm
  simp only [twoRhoOn_def, true_and, hl.lt_iff_gt]
  calc
    _ = -((2 * (#((Ioi i).filter (fun a ↦ s i = s a.val)) : ℤ) - #(Ioi i)) -
        (2 * (#((Iio i).filter (fun a ↦ s i = s a.val)) : ℤ) - #(Iio i))) := by
      simp only [@and_comm (gridBaseSign (h + 1) 0 0 i = _) _, ← filter_filter,
        filter_gt_eq_Iio, filter_lt_eq_Ioi, s]
      ring
    _ = -((s i : ℤ) * ((∑ a ∈ range (h + m + e), (s a : ℤ)) -
        (∑ a ∈ range (i.val + 1), (s a : ℤ)) - (∑ a ∈ range i, (s a : ℤ)))) := by
      rw [hcard, hcard, ← mul_sub, hsumAfter, hsumBefore,
        sum_Ico_eq_sub _ (Nat.succ_le_of_lt i.isLt)]
    _ = _ := by
      simp only [s, coe_gridBaseSign_succ_zero_zero, baseRow_signed_prefix_difference_eq hm he]
      split <;> ring

/-- Apply the doubled lowest `K`-type identity to the ordered base row and evaluate its
signed root counts. The parameter shift `e` is zero on the ordinary row and one on the
extended row. -/
private theorem two_mul_lowestKType_baseRow_eq {k κ g m e : ℕ} (hk : 0 < k) (hk₂ : Even k)
    (hm : Even m) (he : e ≤ 1)
    (horder : StrictAnti (fun i : Fin (k - 1 + m + e) ↦ targetParameter k κ g i))
    (i : Fin (k - 1 + m + e)) :
    2 * lowestKType (fun a : Fin (k - 1 + m + e) ↦ gridBaseSign k 0 0 a)
        (fun a ↦ 2 * targetParameter k κ g a + e) i =
      2 * targetParameter k κ g i + e +
        (if (i : ℕ) < k - 1 then 2 * (i.val : ℤ) + 1 - (k - 1 : ℕ) - e
          else (gridBaseSign k 0 0 i : ℤ) * (((k - 1 : ℕ) : ℤ) + 1 - e)) := by
  let l (a : Fin (k - 1 + m + e)) := 2 * targetParameter k κ g a + e
  have hl : StrictAnti l := fun a b hab ↦ by
    have hab' : targetParameter k κ g b < targetParameter k κ g a := horder hab
    dsimp only [l]
    omega
  have hpar : Even (l i + Fintype.card (Fin (k - 1 + m + e)) - 1) := by
    obtain ⟨p, hp⟩ := hk₂
    obtain ⟨q, hq⟩ := hm
    refine ⟨targetParameter k κ g i + (p : ℤ) + q + e - 1, ?_⟩
    simp only [l, Fintype.card_fin]
    omega
  have hsign : gridBaseSign (k - 1 + 1) 0 0 = gridBaseSign k 0 0 := by
    rw [Nat.sub_add_cancel hk]
  rw [two_mul_lowestKType _ hl.injective i hpar, add_sub_assoc, ← hsign,
    twoRhoOn_sub_two_mul_twoRhoOn_baseRow hm he hl]

/-- For the ordered base row with even `k` and `m`, the doubled lowest `K`-type
vanishes at each coordinate of the positive stem. -/
theorem two_mul_lowestKType_baseRow_eq_zero_of_lt_sub_one {k κ g m e : ℕ}
    (hk₂ : Even k) (hm : Even m) (he : e ≤ 1)
    (horder : StrictAnti (fun i : Fin (k - 1 + m + e) ↦ targetParameter k κ g i))
    (i : Fin (k - 1 + m + e)) (hi : (i : ℕ) < k - 1) :
    2 * lowestKType (fun a : Fin (k - 1 + m + e) ↦ gridBaseSign k 0 0 a)
      (fun a ↦ 2 * targetParameter k κ g a + e) i = 0 := by
  rw [two_mul_lowestKType_baseRow_eq (by omega) hk₂ hm he horder, ite_eq_left hi,
    targetParameter_of_succ_lt _ _ (by omega : i.val + 1 < k)]
  rw [Nat.even_iff] at hk₂
  omega

/-- The doubled lowest `K`-type on the tail is an arithmetic progression with an alternating
Weyl correction of magnitude `k - e`. The tail index `a` is counted from zero. -/
theorem two_mul_lowestKType_baseRow_sub_one_add {k κ g m e : ℕ} (hk : 0 < k) (hk₂ : Even k)
    (hm : Even m) (he : e ≤ 1)
    (horder : StrictAnti (fun i : Fin (k - 1 + m + e) ↦ targetParameter k κ g i))
    (a : Fin (m + e)) :
    2 * lowestKType (fun b : Fin (k - 1 + m + e) ↦ gridBaseSign k 0 0 b)
        (fun b ↦ 2 * targetParameter k κ g b + e) ⟨k - 1 + a, by have := a.isLt; omega⟩ =
      -2 * (κ : ℤ) - 4 * ((a : ℕ) + 1 : ℤ) * g + e + (-1 : ℤ) ^ a.val * ((k : ℤ) - e) := by
  rw [two_mul_lowestKType_baseRow_eq hk hk₂ hm he horder]
  simp only [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)),
    targetParameter_sub_one_add hk, coe_gridBaseSign_zero_zero hk, Nat.add_sub_cancel_left]
  have hh : ((k - 1 : ℕ) : ℤ) + 1 - e = (k : ℤ) - e := by omega
  rw [hh]
  ring

/-- The doubled lowest `K`-type of the base row vanishes on its positive stem. Under
`k < 2g` and `(m + e)g ≤ κ + g`, it decreases strictly on the alternating tail and lies
there in `[-6B, -2B]`, where `B = κ + g`. The condition `e ≤ 1` covers the ordinary row
(`e = 0`) and the enlarged row (`e = 1`), whose doubled parameter is shifted by one. -/
theorem two_mul_lowestKType_baseRow_eq_zero_and_strictAnti_and_mem_Icc
    {k κ g m e : ℕ} (hk : 0 < k) (hk₂ : Even k) (hm : Even m) (he : e ≤ 1)
    (hg : k < 2 * g) (hκ : (m + e) * g ≤ κ + g) :
    let w (i : Fin (k - 1 + m + e)) :=
      2 * lowestKType (fun a : Fin (k - 1 + m + e) ↦ gridBaseSign k 0 0 a)
        (fun a ↦ 2 * targetParameter k κ g a + e) i
    let tail (a : Fin (m + e)) := w ⟨k - 1 + a, by have := a.isLt; omega⟩
    (∀ i : Fin (k - 1 + m + e), (i : ℕ) < k - 1 → w i = 0) ∧
      StrictAnti tail ∧ ∀ a, tail a ∈ Set.Icc (-(6 * ((κ : ℤ) + g))) (-(2 * ((κ : ℤ) + g))) := by
  have hanti : StrictAnti (targetParameter k κ g) :=
    strictAnti_targetParameter_iff.mpr ⟨by omega, fun _ ↦ by omega⟩
  have horder : StrictAnti (fun i : Fin (k - 1 + m + e) ↦ targetParameter k κ g i) :=
    fun _ _ hab ↦ hanti (Fin.lt_def.mp hab)
  have htail := two_mul_lowestKType_baseRow_sub_one_add hk hk₂ hm he horder
  have hcorr (a : Fin (m + e)) :
      (-(k : ℤ) ≤ (-1 : ℤ) ^ a.val * ((k : ℤ) - e)) ∧
        ((-1 : ℤ) ^ a.val * ((k : ℤ) - e) ≤ k) := by
    rw [neg_one_pow_eq_ite]
    split
    · simp only [one_mul]
      exact ⟨by omega, by omega⟩
    · simp only [neg_one_mul]
      exact ⟨by omega, by omega⟩
  have hg' : (k : ℤ) < 2 * g := by exact_mod_cast hg
  refine ⟨two_mul_lowestKType_baseRow_eq_zero_of_lt_sub_one hk₂ hm he horder, ?_, ?_⟩
  · intro a b hab
    dsimp only
    rw [htail a, htail b]
    have hstep : (1 : ℤ) ≤ (b : ℕ) - (a : ℕ) := by have := Fin.lt_def.mp hab; omega
    have hmulg := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg (α := ℤ) g)
    nlinarith only [hmulg, (hcorr a).1, (hcorr b).2, hg']
  · intro a
    dsimp only
    rw [htail a]
    have ha : ((a : ℕ) + 1 : ℤ) ≤ (m : ℤ) + e := by have := a.isLt; omega
    have hmul := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℤ) g)
    have hlow := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (a : ℕ) + 1)
      (Nat.cast_nonneg (α := ℤ) g)
    have hκ' : ((m : ℤ) + e) * g ≤ κ + g := by exact_mod_cast hκ
    have he' : (e : ℤ) ≤ 1 := by exact_mod_cast he
    have hg'' : (k : ℤ) + 1 ≤ 2 * g := by omega
    exact ⟨by nlinarith only [hmul, hκ', hg', (hcorr a).1, Nat.cast_nonneg (α := ℤ) e],
      by nlinarith only [hlow, hg'', he', (hcorr a).2]⟩

/-- The base row is steep (`TauCeti.DiscreteSeries.IsSteep`) for `B = κ + g` and the splitting of
`Fin (k - 1 + m + e)` into the stem `Fin (k - 1)` and the tail `Fin (m + e)`, under the hypotheses
of `two_mul_lowestKType_baseRow_eq_zero_and_strictAnti_and_mem_Icc`. -/
theorem isSteep_baseRow {k κ g m e : ℕ} (hk : 0 < k) (hk₂ : Even k) (hm : Even m) (he : e ≤ 1)
    (hg : k < 2 * g) (hκ : (m + e) * g ≤ κ + g) :
    DiscreteSeries.IsSteep (fun a : Fin (k - 1 + m + e) ↦ gridBaseSign k 0 0 a)
      (fun a ↦ 2 * targetParameter k κ g a + e) ((κ : ℝ) + g)
      (finSumFinEquiv.trans (finCongr (Nat.add_assoc (k - 1) m e).symm)) := by
  obtain ⟨hstem, hanti, hmem⟩ :=
    two_mul_lowestKType_baseRow_eq_zero_and_strictAnti_and_mem_Icc hk hk₂ hm he hg hκ
  have hinl (x : Fin (k - 1)) : (finSumFinEquiv.trans (finCongr (Nat.add_assoc (k - 1) m e).symm))
      (.inl x) = ⟨x, by omega⟩ := Fin.ext (by simp)
  have hinr (a : Fin (m + e)) : (finSumFinEquiv.trans (finCongr (Nat.add_assoc (k - 1) m e).symm))
      (.inr a) = ⟨k - 1 + a, by omega⟩ := Fin.ext (by simp)
  refine ⟨fun x ↦ ?_, fun a ↦ ?_, fun x ↦ ?_, fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · have hx : (x : ℕ) - (k - 1) = 0 := by omega
    rw [hinl]
    exact Units.ext (by simp [coe_gridBaseSign_zero_zero hk, hx])
  · rw [hinr]
    exact Units.ext (by simp [coe_gridBaseSign_zero_zero hk])
  · rw [hinl]
    exact (mul_eq_zero.mp (hstem ⟨x, by omega⟩ (by simp))).resolve_left two_ne_zero
  · have := hanti hab
    dsimp only at this ⊢
    rw [hinr, hinr]
    omega
  · obtain ⟨h₁, h₂⟩ := hmem a
    dsimp only at h₁ h₂
    rw [hinr, Set.mem_Icc]
    exact ⟨by exact_mod_cast (by omega : -3 * ((κ : ℤ) + g) ≤ _),
      by exact_mod_cast (by omega : _ ≤ -((κ : ℤ) + g))⟩

end TauCeti.OneSidedBound
