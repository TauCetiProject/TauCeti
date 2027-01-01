/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.AtTopBot.ModEq
import TauCeti.Topology.Order.IntermediateValue

/-!
# Real zeros from alternating samples

A continuous real-valued curve in the complex plane has infinitely many zeros if its
rescaled values along a sequence of squares tending to infinity approach alternating signs.
-/

public section

open Filter Set

/-- Let `g` be a continuous function with real values. If, up to positive factors, `g` is close to
`(-1) ^ j` at the squares of numbers `k j → ∞`, then it has infinitely many real zeros. -/
theorem Continuous.infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le {g : ℝ → ℂ} (hg : Continuous g)
    (hre : ∀ a, (g a).im = 0) {k c : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hc : ∀ j, 0 ≤ c j)
    {C : ℝ} (h : ∀ᶠ j in atTop, ‖(c j : ℂ) * g (k j ^ 2) - (-1) ^ j‖ ≤ C / k j) :
    {a : ℝ | g a = 0}.Infinite := by
  have hlt : ∀ᶠ j in atTop, |c j * (g (k j ^ 2)).re - (-1) ^ j| < 1 := by
    filter_upwards [h, (tendsto_const_nhds.div_atTop hk).eventually_lt_const one_pos] with j hj hj1
    refine lt_of_le_of_lt ?_ (hj.trans_lt hj1)
    have hsub : c j * (g (k j ^ 2)).re - (-1) ^ j = ((c j : ℂ) * g (k j ^ 2) - (-1) ^ j).re := by
      rw [Complex.sub_re, Complex.re_ofReal_mul]
      norm_cast
    exact hsub ▸ Complex.abs_re_le_norm _
  have hsq : Tendsto (fun j ↦ k j ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hk
  have hpos : ∃ᶠ a in atTop, 0 ≤ (g a).re := by
    refine hsq.frequently ((Nat.frequently_even.and_eventually hlt).mono fun j ⟨hj, hj1⟩ ↦ ?_)
    rw [hj.neg_one_pow, abs_lt] at hj1
    exact (pos_of_mul_pos_right (by linarith [hj1.1]) (hc j)).le
  have hneg : ∃ᶠ a in atTop, (g a).re ≤ 0 := by
    refine hsq.frequently ((Nat.frequently_odd.and_eventually hlt).mono fun j ⟨hj, hj1⟩ ↦ ?_)
    rw [hj.neg_one_pow, abs_lt] at hj1
    exact (neg_of_mul_neg_right (by linarith [hj1.2]) (hc j)).le
  have hzero := (Complex.continuous_re.comp hg).frequently_atTop_eq hneg hpos
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨a, hba, ha⟩ := (frequently_atTop'.1 hzero) b
  exact (hb (Complex.ext ha (hre a))).not_gt hba
