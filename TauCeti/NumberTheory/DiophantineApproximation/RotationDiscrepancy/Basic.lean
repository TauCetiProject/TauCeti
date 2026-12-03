/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Star discrepancy of finite samples

`Fin.starDiscrepancy` is the supremum of the absolute errors over cuts in
`Set.Icc 0 1`. `Fin.add_mul_starDiscrepancy_append_le` bounds the
size-weighted discrepancy of `Fin.append` by the sum of those of the two samples.
-/

public section

namespace Fin

/-- The star discrepancy of a finite real sample, using strict cuts in `Set.Icc 0 1`.
The empty sample has discrepancy zero. -/
noncomputable def starDiscrepancy {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else
    sSup {v : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
      v = |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t|}

/-- The star discrepancy of the empty sample is zero. -/
@[simp]
theorem starDiscrepancy_zero (x : Fin 0 → ℝ) : starDiscrepancy x = 0 := by
  rfl

/-- For a nonempty sample, `Fin.starDiscrepancy` is the supremum of the absolute errors
in the proportions below cuts in `Set.Icc 0 1`. -/
@[simp]
theorem starDiscrepancy_of_ne_zero {n : ℕ} (x : Fin n → ℝ) (hn : n ≠ 0) :
    starDiscrepancy x = sSup {v : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
      v = |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t|} := by
  rw [starDiscrepancy, ite_eq_right hn]

/-- At any cut in `Set.Icc 0 1`, the absolute error of the count relative to `n * t`
is bounded by the sample size times its star discrepancy. -/
theorem abs_card_filter_sub_mul_le_mul_starDiscrepancy {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) - n * t| ≤ n * starDiscrepancy x := by
  by_cases hn : n = 0
  · subst n
    simp
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbounded : BddAbove {v : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1,
      v = |((Finset.univ.filter fun i ↦ x i < u).card : ℝ) / n - u|} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hcard : ((Finset.univ.filter fun i ↦ x i < u).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
    have hfreq : ((Finset.univ.filter fun i ↦ x i < u).card : ℝ) / n ≤ 1 :=
      (div_le_iff₀ hn').2 (by simpa only [one_mul] using hcard)
    have hnonneg : 0 ≤ ((Finset.univ.filter fun i ↦ x i < u).card : ℝ) / n :=
      div_nonneg (Nat.cast_nonneg _) hn'.le
    exact abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcut : |((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n - t| ≤
      starDiscrepancy x := by
    rw [starDiscrepancy_of_ne_zero x hn]
    exact le_csSup hbounded ⟨t, ht, rfl⟩
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn'] at hcut
  exact (div_le_iff₀' hn').1 hcut

/-- Filtering a tuple appended from two tuples by a decidable predicate splits its
cardinality into the sum of the two filtered cardinalities. -/
theorem card_filter_append {α : Type*} {m n : ℕ} (x : Fin m → α) (y : Fin n → α)
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin (m + n) ↦ p (Fin.append x y i)).card =
      (Finset.univ.filter fun i : Fin m ↦ p (x i)).card +
        (Finset.univ.filter fun i : Fin n ↦ p (y i)).card := by
  simp only [Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The size-weighted star discrepancy is subadditive under `Fin.append`.
This is the triangle inequality used in Niederreiter, *Random Number Generation and
Quasi-Monte Carlo Methods*, proof of Theorem 3.3. -/
theorem add_mul_starDiscrepancy_append_le {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ((m + n : ℕ) : ℝ) * starDiscrepancy (Fin.append x y) ≤
      m * starDiscrepancy x + n * starDiscrepancy y := by
  by_cases h : m + n = 0
  · obtain ⟨hm, hn⟩ := Nat.add_eq_zero_iff.mp h
    simp [hm, hn]
  have hpos : 0 < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  rw [starDiscrepancy_of_ne_zero (Fin.append x y) h, ← le_div_iff₀' hpos]
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  have hcount :
      ((Finset.univ.filter fun i ↦ Fin.append x y i < t).card : ℝ) =
        (Finset.univ.filter fun i ↦ x i < t).card +
          (Finset.univ.filter fun i ↦ y i < t).card := by
    exact_mod_cast card_filter_append x y (fun z : ℝ ↦ z < t)
  rw [hcount, Nat.cast_add, add_mul, add_sub_add_comm]
  exact (abs_add_le ..).trans <| add_le_add
    (abs_card_filter_sub_mul_le_mul_starDiscrepancy x ht)
    (abs_card_filter_sub_mul_le_mul_starDiscrepancy y ht)

end Fin
