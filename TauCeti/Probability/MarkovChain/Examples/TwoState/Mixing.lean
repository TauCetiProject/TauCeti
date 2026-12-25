/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.MarkovChain.Mixing

/-!
# Exact mixing times for two-state chains

For switching probabilities `a` and `b`, the distance between starts decays by the factor
`|1 - a - b|` at every step. The distance to equilibrium has the same factor, with initial
value the larger equilibrium mass. Thus the first time within a prescribed tolerance can be
computed by a logarithm, except when the rows agree, the distance is constant, or the
tolerance is nonpositive.

We use the normalization of Levin and Peres, *Markov Chains and Mixing Times*, second edition,
Chapter 4, and the exact contraction formula `TauCeti.Probability.tvDist_twoStateChain_pow_comp`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENat

namespace TauCeti.Probability

variable (a b : unitInterval)

/-- The worst distance between starts is attained by starting at opposite states. -/
theorem twoStateChain_tvBetweenStarts (t : ℕ) :
    (twoStateChain a b).tvBetweenStarts t = |1 - (a : ℝ) - b| ^ t := by
  have h (x y : Bool) :
      tvDist ((twoStateChain a b ^ t) x) ((twoStateChain a b ^ t) y) / 2 =
        |1 - (a : ℝ) - b| ^ t * (tvDist (Measure.dirac x) (Measure.dirac y) / 2) := by
    rw [← Measure.dirac_bind (twoStateChain a b ^ t).measurable,
      ← Measure.dirac_bind (twoStateChain a b ^ t).measurable,
      tvDist_twoStateChain_pow_comp a b t (by simp), mul_div_assoc]
  refine le_antisymm (Kernel.tvBetweenStarts_le_iff.mpr fun x y ↦ ?_) ?_
  · rw [h]
    exact mul_le_of_le_one_right (by positivity) tvDist_div_two_le_one
  · have hl := (twoStateChain a b).tvDist_pow_apply_div_two_le_tvBetweenStarts
      (t := t) false true
    rw [h] at hl
    simpa [Measure.dirac_real_apply] using hl

/-- The worst distance to the chosen equilibrium, including the identity chain, whose
chosen equilibrium is the point mass at `false`. -/
theorem twoStateChain_tvToStationary (t : ℕ) :
    (twoStateChain a b).tvToStationary (twoStateEquilibrium a b) t =
      max ((a : ℝ) / (a + b)) (1 - (a : ℝ) / (a + b)) * |1 - (a : ℝ) - b| ^ t := by
  refine eq_of_forall_ge_iff fun r ↦ ?_
  rw [Kernel.tvToStationary_le_iff, Bool.forall_bool,
    tvDist_twoStateChain_pow_false_twoStateEquilibrium,
    tvDist_twoStateChain_pow_true_twoStateEquilibrium,
    max_mul_of_nonneg _ _ (by positivity), max_le_iff]
  ring_nf

/-- When at least one switch is possible, the initial factor is the larger switching
probability divided by their sum. -/
theorem twoStateChain_tvToStationary_of_add_ne_zero (hab : (a : ℝ) + b ≠ 0) (t : ℕ) :
    (twoStateChain a b).tvToStationary (twoStateEquilibrium a b) t =
      max (a : ℝ) b / (a + b) * |1 - (a : ℝ) - b| ^ t := by
  rw [twoStateChain_tvToStationary, ← twoStateEquilibrium_real_false,
    twoStateEquilibrium_real_false_of_add_ne_zero a b hab,
    max_div_div_right (add_nonneg a.property.1 b.property.1)]

/-- Exact mixing time at every real tolerance. Below the initial distance, coincident rows
give mixing in one step for nonnegative tolerance. Otherwise a constant distance or a
nonpositive tolerance gives infinite mixing time, and the remaining case is geometric. -/
theorem twoStateChain_mixingTime (ε : ℝ) :
    (twoStateChain a b).mixingTime (twoStateEquilibrium a b) ε =
      let d := max ((a : ℝ) / (a + b)) (1 - (a : ℝ) / (a + b))
      let r := |1 - (a : ℝ) - b|
      if d ≤ ε then 0 else if ε < 0 then ⊤ else if r = 0 then 1
      else if r = 1 ∨ ε = 0 then ⊤ else (⌈Real.logb r (ε / d)⌉₊ : ℕ∞) := by
  let d := max ((a : ℝ) / (a + b)) (1 - (a : ℝ) / (a + b))
  let r := |1 - (a : ℝ) - b|
  have hd : 0 < d := by
    unfold d
    rw [lt_max_iff]
    grind
  have hr : r ≤ 1 := by
    simpa only [twoStateChain_tvBetweenStarts, pow_one] using
      (Kernel.tvBetweenStarts_le_one (κ := twoStateChain a b) (t := 1))
  refine eq_of_forall_ge_iff <| ENat.recTopCoe (by simp) fun t ↦ ?_
  rw [Kernel.mixingTime_le_iff, twoStateChain_tvToStationary]
  dsimp only
  by_cases h : d ≤ ε
  · rw [ite_eq_left h]
    exact iff_of_true ((mul_le_of_le_one_right hd.le
      (pow_le_one₀ (abs_nonneg _) hr)).trans h) (by simp)
  rw [ite_eq_right h]
  split_ifs with hε hzero hconst
  · exact iff_of_false (not_le.mpr (hε.trans_le (mul_nonneg hd.le (pow_nonneg (abs_nonneg _) t))))
      (by simp)
  · cases t with
    | zero =>
      rw [pow_zero, mul_one]
      exact iff_of_false h (by simp)
    | succ t => simp [hzero, le_of_not_gt hε]
  · have hp : 0 < r := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
    rcases hconst with heq | heq
    · rw [heq, one_pow, mul_one]
      exact iff_of_false h (by simp)
    · rw [heq]
      exact iff_of_false (not_le.mpr (mul_pos hd (pow_pos hp t))) (by simp)
  · have hp : 0 < r := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
    have hlt : r < 1 := lt_of_le_of_ne hr (fun e ↦ hconst (.inl e))
    have he : 0 < ε := lt_of_le_of_ne (le_of_not_gt hε) (fun e ↦ hconst (.inr e.symm))
    rw [ENat.natCast_le_natCast, Nat.ceil_le,
      Real.logb_le_iff_le_rpow_of_base_lt_one hp hlt (div_pos he hd), Real.rpow_natCast,
      le_div_iff₀ hd, mul_comm]

end TauCeti.Probability
