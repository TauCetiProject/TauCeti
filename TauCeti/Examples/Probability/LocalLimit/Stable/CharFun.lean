/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.CharFun
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Int
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Examples for the characteristic function bound in a stable domain

* The exponent `α / 2` for positive norming constants, the form used in local limit theorems.
* For standard Cauchy summands with the norming constants `n`, the bound with exponent `1 / 2`
  holds with `c = 1` for every `n ≥ 1` and every `|t| ≥ 1`.
* For integer-valued summands and norming constants with `|a n| ≥ 1` infinitely often, which holds
  whenever `|a n| → ∞`, the bound fails on `1 ≤ |t| ≤ δ |a n|` when `δ ≥ 2 π`, whatever the
  constant and the exponent, because the characteristic function equals `1` at `2 π`.
-/

open MeasureTheory ProbabilityTheory Filter TauCeti
open scoped Real

namespace TauCeti.Examples.LocalLimitStableCharFun

/-- The bound with exponent `α / 2`, for positive norming constants. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (ν : Measure ℝ) [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ δ > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * a n →
      ‖charFun (P.map (X 0)) (t / a n)‖ ^ n ≤ Real.exp (-c * |t| ^ (α / 2)) := by
  simpa only [abs_of_pos (ha _), neg_mul, one_div_mul_eq_div] using
    hindep.exists_norm_charFun_pow_le_exp hident hν hconv one_half_lt_one

/-- For the standard Cauchy law, `‖φ(t / n)‖ ^ n = exp (-|t|) ≤ exp (-|t| ^ (1 / 2))` for
`|t| ≥ 1`. -/
example {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖charFun (cauchyMeasure 0 1) (t / n)‖ ^ n ≤ Real.exp (-|t| ^ (1 / 2 : ℝ)) := by
  have hnorm : ‖charFun (cauchyMeasure 0 1) (t / n)‖ ^ n = Real.exp (-|t|) := by
    rw [Probability.charFun_cauchyMeasure, Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp [abs_div, mul_div_cancel₀, hn]
  rw [hnorm, Real.exp_le_exp, neg_le_neg_iff]
  exact Real.rpow_le_self_of_one_le ht (by norm_num)

/-- For integer-valued summands the bound fails at `t = 2 π a n`, so `δ < 2 π` is necessary if
`|a n| ≥ 1` infinitely often. -/
example (μ : Measure ℤ) [IsProbabilityMeasure μ] {a : ℕ → ℝ} (ha : ∃ᶠ n in atTop, 1 ≤ |a n|)
    {δ c : ℝ} (hδ : 2 * π ≤ δ) (hc : 0 < c) (s : ℝ) :
    ¬ ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * |a n| →
      ‖charFun (μ.map (Int.cast : ℤ → ℝ)) (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ s)) := by
  intro h
  obtain ⟨n, han, hn⟩ := (ha.and_eventually h).exists
  have ha0 : a n ≠ 0 := by
    intro h0
    norm_num [h0] at han
  have habs : |2 * π * a n| = 2 * π * |a n| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]
  have hone : charFun (μ.map (Int.cast : ℤ → ℝ)) (2 * π) = 1 := by
    simpa using periodic_charFun_map_intCast (μ := μ) 0
  have h1 : 1 ≤ 2 * π * |a n| := by nlinarith [Real.two_le_pi]
  have := hn (2 * π * a n) (by rwa [habs]) (by rw [habs]; gcongr)
  rw [mul_div_cancel_right₀ _ ha0, hone, norm_one, one_pow, Real.one_le_exp_iff] at this
  have hpos : 0 < c * |2 * π * a n| ^ s := by positivity
  linarith

end TauCeti.Examples.LocalLimitStableCharFun
