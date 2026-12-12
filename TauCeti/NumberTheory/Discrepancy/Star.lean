/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Finset.Card
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Star discrepancy of finite samples

`TauCeti.starDiscrepancy` is the supremum of the absolute errors over cuts in
`Set.Icc 0 1` for a nonempty sample, and zero for the empty sample.
`TauCeti.starDiscrepancy_le_of_forall` bounds it from cutwise estimates, and
`TauCeti.mul_starDiscrepancy_le_iff` characterizes bounds in terms of count errors.
`TauCeti.add_mul_starDiscrepancy_append_le` bounds the size-weighted discrepancy
of `Fin.append` by the sum of those of the two samples.
-/

public section

namespace TauCeti

/-- The star discrepancy of a finite real sample, using strict cuts in `Set.Icc 0 1`.
The empty sample has discrepancy zero. -/
noncomputable def starDiscrepancy {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else
    sSup ((fun t : ℝ ↦ |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t|) ''
      Set.Icc 0 1)

/-- The star discrepancy of the empty sample is zero. -/
@[simp]
theorem starDiscrepancy_empty (x : Fin 0 → ℝ) : starDiscrepancy x = 0 := by
  rw [starDiscrepancy, ite_eq_left rfl]

/-- For a nonempty sample, `starDiscrepancy` is the supremum of the absolute errors
in the proportions below cuts in `Set.Icc 0 1`. -/
theorem starDiscrepancy_of_ne_zero {n : ℕ} (x : Fin n → ℝ) (hn : n ≠ 0) :
    starDiscrepancy x = sSup
      ((fun t : ℝ ↦ |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t|) ''
        Set.Icc 0 1) := by
  rw [starDiscrepancy, ite_eq_right hn]

/-- The absolute error of the proportion below a cut in `Set.Icc 0 1` is at most one. -/
theorem abs_card_filter_div_sub_le_one {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t| ≤ 1 := by
  have hcount : ((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n ∈ Set.Icc 0 1 := by
    simpa only [Fintype.card_fin] using
      (Finset.univ.filter fun i ↦ x i < t).card_div_fintype_card_mem_Icc (K := ℝ)
  exact abs_sub_le_of_nonneg_of_le hcount.1 hcount.2 ht.1 ht.2

/-- For a nonempty sample, `starDiscrepancy` bounds the absolute error at each
cut in `Set.Icc 0 1`. -/
theorem abs_card_filter_div_sub_le_starDiscrepancy {n : ℕ} (x : Fin n → ℝ)
    (hn : n ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t| ≤ starDiscrepancy x := by
  rw [starDiscrepancy_of_ne_zero x hn]
  refine le_csSup ⟨1, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact abs_card_filter_div_sub_le_one x hu

open Set Filter in
open scoped Topology in
/-- Closed cuts obey the same star-discrepancy bound as strict cuts. -/
theorem abs_card_filter_le_div_sub_le_starDiscrepancy {n : ℕ} (x : Fin n → ℝ)
    (hn : n ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |((Finset.univ.filter fun i ↦ x i ≤ t).card : ℝ) / n - t| ≤ TauCeti.starDiscrepancy x := by
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hc : ((Finset.univ.filter fun i ↦ x i ≤ 1).card : ℝ) / n ≤ 1 := by
      simpa only [Fintype.card_fin] using
        ((Finset.univ.filter fun i ↦ x i ≤ 1).card_div_fintype_card_mem_Icc (K := ℝ)).2
    have hm : (Finset.univ.filter fun i ↦ x i < 1).card ≤
        (Finset.univ.filter fun i ↦ x i ≤ 1).card :=
      Finset.card_le_card (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩)
    refine le_trans ?_ (abs_card_filter_div_sub_le_starDiscrepancy x hn ht)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc)]
    refine le_trans ?_ (neg_le_abs _)
    rw [neg_sub]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)) _
  have he (i : Fin n) : ∀ᶠ u in 𝓝[>] t, x i < u ↔ x i ≤ t := by
    by_cases h : x i ≤ t
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact iff_of_true (h.trans_lt hu) h
    · filter_upwards [(gt_mem_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with u hu
      exact iff_of_false (not_lt.mpr hu.le) h
  let a := ((Finset.univ.filter fun i ↦ x i ≤ t).card : ℝ) / n
  have hlim : Tendsto (fun u : ℝ ↦ |a - u|) (𝓝[>] t) (𝓝 |a - t|) :=
    ((continuous_const.sub continuous_id).abs.tendsto t).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [eventually_all.mpr he, self_mem_nhdsWithin,
    (gt_mem_nhds ht1).filter_mono nhdsWithin_le_nhds] with u hu htu hu1
  have hc : (Finset.univ.filter fun i ↦ x i ≤ t) = Finset.univ.filter fun i ↦ x i < u :=
    Finset.filter_congr fun i _ ↦ (hu i).symm
  simpa only [a, hc] using
    TauCeti.abs_card_filter_div_sub_le_starDiscrepancy x hn ⟨ht.1.trans (le_of_lt htu), hu1.le⟩

/-- The star discrepancy is nonnegative, including for the empty sample. -/
theorem starDiscrepancy_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ starDiscrepancy x := by
  by_cases hn : n = 0
  · subst n
    simp
  exact (abs_nonneg _).trans (abs_card_filter_div_sub_le_starDiscrepancy x hn
    ⟨le_rfl, zero_le_one⟩)

/-- An upper bound for the absolute error at every cut in `Set.Icc 0 1` bounds
the star discrepancy. -/
theorem starDiscrepancy_le_of_forall {n : ℕ} (x : Fin n → ℝ) {c : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t| ≤ c) :
    starDiscrepancy x ≤ c := by
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  by_cases hn : n = 0
  · subst n
    rw [starDiscrepancy_empty]
    exact (abs_nonneg _).trans (h 0 hzero)
  rw [starDiscrepancy_of_ne_zero x hn]
  refine csSup_le ⟨_, 0, hzero, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- At any cut in `Set.Icc 0 1`, the absolute error of the count relative to `n * t`
is bounded by the sample size times its star discrepancy. -/
theorem abs_card_filter_sub_mul_le_mul_starDiscrepancy {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) - n * t| ≤ n * starDiscrepancy x := by
  by_cases hn : n = 0
  · subst n
    simp
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← div_le_iff₀' hpos]
  simpa only [div_sub' hpos.ne', abs_div, abs_of_pos hpos] using
    abs_card_filter_div_sub_le_starDiscrepancy x hn ht

/-- A bound on the sample size times `starDiscrepancy` is equivalent to the same bound on
the absolute error of the count at every cut in `Set.Icc 0 1`, including for an empty sample.

This is not a simp rule: it expands a numerical bound into a universally quantified one. -/
theorem mul_starDiscrepancy_le_iff {n : ℕ} (x : Fin n → ℝ) {c : ℝ} :
    n * starDiscrepancy x ≤ c ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) - n * t| ≤ c := by
  refine ⟨fun h t ht ↦ (abs_card_filter_sub_mul_le_mul_starDiscrepancy x ht).trans h, ?_⟩
  intro h
  by_cases hn : n = 0
  · subst n
    simpa using h 0 ⟨le_rfl, zero_le_one⟩
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← le_div_iff₀' hpos]
  apply starDiscrepancy_le_of_forall
  intro t ht
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (h t ht) hpos.le

/-- The size-weighted star discrepancy is subadditive under `Fin.append`.
This is the triangle inequality used in Niederreiter, *Random Number Generation and
Quasi-Monte Carlo Methods*, proof of Theorem 3.3. -/
theorem add_mul_starDiscrepancy_append_le {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ((m + n : ℕ) : ℝ) * starDiscrepancy (Fin.append x y) ≤
      m * starDiscrepancy x + n * starDiscrepancy y := by
  apply (mul_starDiscrepancy_le_iff (Fin.append x y)).2
  intro t ht
  have hcount :
      ((Finset.univ.filter fun i ↦ Fin.append x y i < t).card : ℝ) =
        (Finset.univ.filter fun i ↦ x i < t).card +
          (Finset.univ.filter fun i ↦ y i < t).card := by
    exact_mod_cast Fin.card_filter_append x y (fun z : ℝ ↦ z < t)
  rw [hcount, Nat.cast_add, add_mul, add_sub_add_comm]
  exact (abs_add_le ..).trans <| add_le_add
    (abs_card_filter_sub_mul_le_mul_starDiscrepancy x ht)
    (abs_card_filter_sub_mul_le_mul_starDiscrepancy y ht)

end TauCeti
