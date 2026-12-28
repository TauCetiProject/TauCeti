/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.GiantComponent
import TauCeti.Probability.GaltonWatson.PoissonExtinction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regression examples: the giant component of `G(n, 2 / n)`

* The root `ζ` for `c = 2` lies in `(0.79, 0.8)`; its value is `0.7968...`.
* The largest component of `G(n, 2 / n)` differs from `ζ n` by at least `n ^ (3 / 4)` with
  probability `O(n ^ (-δ))` for some `δ > 0`.
* The edge probabilities need not be `c / n`: the perturbation `(2 + n ^ (-1)) / n` has the same
  giant component on the scale `n ^ (3 / 4)`, with an explicit exponent `δ = 1 / 4`.
-/

public section

open Asymptotics Filter MeasureTheory Real SimpleGraph TauCeti.Probability unitInterval

namespace TauCeti.BinomialRandomGraphGiantComponent

/-- The equation `1 - ζ = e ^ (-2 ζ)` for the proportion `ζ` of the vertices of `G(n, 2 / n)` that
lie in the giant component has a root between `0.79` and `0.8`. -/
theorem exists_root_two :
    ∃ ζ : ℝ, 0.79 < ζ ∧ ζ < 0.8 ∧ 1 - ζ = exp (-(2 * ζ)) := by
  obtain ⟨ζ, ⟨hζ0, hζ⟩, -⟩ := existsUnique_pos_one_sub_eq_exp_neg_mul one_lt_two
  rw [NNReal.coe_ofNat] at hζ
  refine ⟨ζ, ?_, ?_, hζ⟩
  · -- Otherwise `1 - e ^ (-1.58) ≤ 0.79`, that is, `1.58 ≤ log (100 / 21)`.
    by_contra! h
    have h₁ : 1 - exp (-(2 * 0.79)) ≤ 0.79 := by
      rcases h.eq_or_lt with rfl | h
      · linarith
      · exact (one_sub_exp_neg_mul_lt hζ hζ0 h).le
    have h₂ : 2 * 0.79 ≤ log (100 / 21) := by
      rw [le_log_iff_exp_le (by norm_num), ← inv_le_inv₀ (by norm_num) (exp_pos _), ← exp_neg]
      norm_num at h₁ ⊢
      linarith
    have h₃ := log_sub_log_le_sub_div (x := 5) (y := 100 / 21) (by norm_num) (by norm_num)
    norm_num at h₂ h₃
    linarith [log_five_lt_d9]
  · -- Otherwise `0.8 ≤ 1 - e ^ (-1.6)`, that is, `log 5 ≤ 1.6`.
    by_contra! h
    have h₁ : 0.8 ≤ 1 - exp (-(2 * 0.8)) := by
      rcases h.eq_or_lt with rfl | h
      · linarith
      · exact (lt_one_sub_exp_neg_mul (by norm_num) h (by linarith)).le
    have h₂ : log 5 ≤ 2 * 0.8 := by
      rw [log_le_iff_le_exp (by norm_num), ← inv_le_inv₀ (exp_pos _) (by norm_num), ← exp_neg]
      norm_num at h₁ ⊢
      linarith
    linarith [log_five_gt_d9]

-- The giant component of `G(n, 2 / n)` on the scale `n ^ (3 / 4)`.
example : ∃ ζ : ℝ, 0.79 < ζ ∧ ζ < 0.8 ∧ ∃ δ : ℝ, 0 < δ ∧
    (fun n : ℕ ↦ G(Fin n, TauCeti.RandomGraph.edgeProb 2 n).real
      {G | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |(G.maxComponentSize : ℝ) - ζ * n|}) =O[atTop]
    fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  obtain ⟨ζ, h₁, h₂, hζ⟩ := exists_root_two
  exact ⟨ζ, h₁, h₂, exists_isBigO_abs_maxComponentSize_sub (by linarith) hζ (by norm_num)
    (by norm_num)⟩

-- A perturbation of the edge probabilities, with the exponent of the bound prescribed.
example {p : ℕ → I} (hp : ∀ᶠ n : ℕ in atTop, n * (p n : ℝ) = 2 + (n : ℝ) ^ (-1 : ℝ)) :
    ∃ ζ : ℝ, 0.79 < ζ ∧ ζ < 0.8 ∧ (fun n : ℕ ↦ G(Fin n, p n).real
      {G | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |(G.maxComponentSize : ℝ) - ζ * n|}) =O[atTop]
    fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨ζ, h₁, h₂, hζ⟩ := exists_root_two
  refine ⟨ζ, h₁, h₂, isBigO_binomialRandom_real_rpow_le_abs_maxComponentSize_sub
    (by linarith) hζ (by norm_num) (EventuallyEq.trans_isLittleO ?_
      ((TauCeti.isLittleO_rpow_rpow_atTop (by norm_num : (-1 : ℝ) < 3 / 4 - 1)).comp_tendsto
        tendsto_natCast_atTop_atTop)) (by norm_num)⟩
  filter_upwards [hp] with n hn
  rw [hn, add_sub_cancel_left, Function.comp_apply]

end TauCeti.BinomialRandomGraphGiantComponent
