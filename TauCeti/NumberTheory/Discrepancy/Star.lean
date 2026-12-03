/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Star discrepancy of finite samples

`TauCeti.starDiscrepancy` is the supremum of the absolute errors over cuts in
`Set.Icc 0 1` for a nonempty sample, and zero for the empty sample.
`TauCeti.starDiscrepancy_le_of_forall` bounds it from cutwise estimates.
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
theorem starDiscrepancy_zero (x : Fin 0 → ℝ) : starDiscrepancy x = 0 := by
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
  have hcard : ((Finset.univ.filter fun i ↦ x i < t).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
  have hfreq : ((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ hcard (Nat.cast_nonneg n)
  have hnonneg : 0 ≤ ((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n)
  exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- For a nonempty sample, `starDiscrepancy` bounds the absolute error at each
cut in `Set.Icc 0 1`. -/
theorem abs_card_filter_div_sub_le_starDiscrepancy {n : ℕ} (x : Fin n → ℝ)
    (hn : n ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t| ≤ starDiscrepancy x := by
  rw [starDiscrepancy_of_ne_zero x hn]
  refine le_csSup ⟨1, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact abs_card_filter_div_sub_le_one x hu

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
    rw [starDiscrepancy_zero]
    exact (abs_nonneg _).trans (h 0 hzero)
  rw [starDiscrepancy_of_ne_zero x hn]
  refine csSup_le ⟨_, 0, hzero, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- For a nonempty sample, the absolute error in the proportion is the
absolute error in the count divided by the sample size. -/
theorem abs_card_filter_div_sub_eq_div {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (hn : n ≠ 0) :
    |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t| =
      |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) - n * t| / n := by
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos]

/-- At any cut in `Set.Icc 0 1`, the absolute error of the count relative to `n * t`
is bounded by the sample size times its star discrepancy. -/
theorem abs_card_filter_sub_mul_le_mul_starDiscrepancy {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) - n * t| ≤ n * starDiscrepancy x := by
  by_cases hn : n = 0
  · subst n
    simp
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← div_le_iff₀' hpos, ← abs_card_filter_div_sub_eq_div x t hn]
  exact abs_card_filter_div_sub_le_starDiscrepancy x hn ht

/-- The size-weighted star discrepancy is subadditive under `Fin.append`.
This is the triangle inequality used in Niederreiter, *Random Number Generation and
Quasi-Monte Carlo Methods*, proof of Theorem 3.3. -/
theorem add_mul_starDiscrepancy_append_le {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ((m + n : ℕ) : ℝ) * starDiscrepancy (Fin.append x y) ≤
      m * starDiscrepancy x + n * starDiscrepancy y := by
  by_cases h : m + n = 0
  · have hcast : ((m + n : ℕ) : ℝ) = 0 := by exact_mod_cast h
    rw [hcast, zero_mul]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (starDiscrepancy_nonneg x))
      (mul_nonneg (Nat.cast_nonneg _) (starDiscrepancy_nonneg y))
  have hpos : 0 < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  rw [← le_div_iff₀' hpos]
  apply starDiscrepancy_le_of_forall
  intro t ht
  rw [abs_card_filter_div_sub_eq_div (Fin.append x y) t h]
  apply div_le_div_of_nonneg_right _ hpos.le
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
