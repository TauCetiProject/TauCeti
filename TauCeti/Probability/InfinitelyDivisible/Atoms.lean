/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Doeblin's criterion for atoms of infinitely divisible laws

A law `μ` on `ℝ` with Lévy–Khintchine triplet `T = (b, σ², ν)` has no atoms if and only if its
Gaussian variance `σ²` is positive or its Lévy measure `ν` is infinite
(`TauCeti.HasLevyTriplet.forall_measure_singleton_eq_zero_iff`). In particular a law with
`σ² = 0` and finite `ν`, a shifted compound Poisson law, has an atom.

Everything is read off the modulus `|φ(t)| = exp (-σ² t² / 2 - ∫ (1 - cos (t x)) dν)` of the
characteristic function, through Wiener's lemma `L⁻¹ ∫₀ᴸ |φ|² → ∑ₓ μ({x})²` as `L → ∞`.

* If `σ² > 0`, then `|φ(t)| → 0` as `t → ∞`, which bounds every atom by any `ε > 0`.
* If `ν` is infinite, then for every `N` it dominates a finite measure `ρ` with `ρ(ℝ) ≥ N` and
  atoms of mass at most `1`. Comparing `|φ|` with the compound Poisson modulus
  `exp (Re (charFun ρ t) - ρ(ℝ))` gives `∑ₓ μ({x})² ≤ exp (-N) + 4 / N`.
* If `σ² = 0` and `ν` is finite, then `|φ| ≥ exp (-2 ν(ℝ))` everywhere, so
  `∑ₓ μ({x})² ≥ exp (-4 ν(ℝ)) > 0`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Proposition 7.16,
  p. 159.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- A positive Gaussian variance makes a law with a triplet diffuse. -/
private theorem HasLevyTriplet.measure_singleton_eq_zero_of_gaussVar_pos (h : HasLevyTriplet μ T)
    (hσ : 0 < T.gaussVar) (a : ℝ) : μ {a} = 0 := by
  -- `|φ(t)| ≤ exp (-σ² t² / 2)` tends to `0`, and an eventual bound on `|φ|` bounds every atom.
  have := h.isProbabilityMeasure
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-(T.gaussVar * t ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by exact_mod_cast hσ)).atTop_div_const
        two_pos
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).1
    (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg)
  rw [zero_add]
  refine measureReal_singleton_le_of_eventually_norm_charFun_le μ ?_ a
  filter_upwards [hlim.eventually (eventually_le_nhds hε)] with t ht
  rw [h.norm_charFun]
  exact (Real.exp_le_exp.2 (le_neg.2 (T.gaussVar_mul_sq_div_two_le_neg_re_exponent t))).trans ht

/-- If `|r| ≤ M`, then `exp (2 (r - M)) ≤ exp (-M) + 4 r² / M²`. -/
private theorem exp_two_mul_sub_le {r M : ℝ} (h : |r| ≤ M) :
    Real.exp (2 * (r - M)) ≤ Real.exp (-M) + 4 / M ^ 2 * r ^ 2 := by
  -- Either `r ≤ M / 2`, or `r > M / 2` and then the second term is at least `1`.
  rcases le_or_gt r (M / 2) with hle | hgt
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  · have hM : 0 < M := by linarith [le_abs_self r]
    have h1 : 1 ≤ 4 / M ^ 2 * r ^ 2 := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      nlinarith
    calc Real.exp (2 * (r - M)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [le_abs_self r])
      _ ≤ _ := h1.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- A bound `‖charFun μ t‖ ≤ exp (Re (charFun ρ t) - ρ(ℝ))` by a compound Poisson modulus gives
`‖charFun μ t‖² ≤ exp (-ρ(ℝ)) + 4 / ρ(ℝ)² * ‖charFun ρ t‖²`. -/
private theorem norm_charFun_sq_le_of_norm_charFun_le_exp (μ ρ : Measure ℝ) {t : ℝ}
    (h : ‖charFun μ t‖ ≤ Real.exp ((charFun ρ t).re - ρ.real univ)) :
    ‖charFun μ t‖ ^ 2 ≤ Real.exp (-ρ.real univ) + 4 / ρ.real univ ^ 2 * ‖charFun ρ t‖ ^ 2 := by
  set M := ρ.real univ
  set r := (charFun ρ t).re
  have hrM : |r| ≤ M := (Complex.abs_re_le_norm _).trans (norm_charFun_le t)
  have hr : r ^ 2 ≤ ‖charFun ρ t‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  calc ‖charFun μ t‖ ^ 2 ≤ Real.exp (r - M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = Real.exp (2 * (r - M)) := by rw [sq, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-M) + 4 / M ^ 2 * r ^ 2 := exp_two_mul_sub_le hrM
    _ ≤ _ := by gcongr

/-- An infinite Lévy measure makes a law with a triplet diffuse: the squared atoms sum to `0`. -/
private theorem HasLevyTriplet.tsum_measureReal_singleton_sq_eq_zero (h : HasLevyTriplet μ T)
    (hν : T.levyMeasure univ = ∞) : ∑' x : ℝ, μ.real {x} ^ 2 = 0 := by
  have := h.isProbabilityMeasure
  -- For every `n`, compare `|φ|` with a compound Poisson modulus of jump mass at least `n + 1`.
  have hle (n : ℕ) : ∑' x : ℝ, μ.real {x} ^ 2 ≤ Real.exp (-(n + 1)) + 4 * (1 / (n + 1)) := by
    obtain ⟨ρ, hρν, hρfin, hρ1, hρN⟩ :=
      T.levyMeasure.exists_le_isFiniteMeasure_forall_measure_singleton_le_one_le_measure_univ
        hν (n + 1)
    have hb := tsum_measureReal_singleton_sq_le_of_norm_charFun_sq_le μ ρ (by positivity)
      fun t ↦ norm_charFun_sq_le_of_norm_charFun_le_exp μ ρ <| by
        rw [h.norm_charFun]
        exact Real.exp_le_exp.2 (T.re_exponent_le_of_le hρν t)
    -- Atoms of mass at most `1` have squares summing to at most `ρ(ℝ)`.
    have hS := ENNReal.toReal_mono (by finiteness) (ρ.tsum_measure_singleton_sq_le hρ1)
    rw [ENNReal.tsum_toReal_eq fun _ ↦ by finiteness, one_mul] at hS
    simp only [ENNReal.toReal_pow, ← measureReal_def] at hS
    have hM := ENNReal.toReal_mono (measure_ne_top ρ univ) hρN
    simp only [ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      ← measureReal_def] at hM
    set M := ρ.real univ
    have hM0 : 0 < M := by linarith
    calc ∑' x : ℝ, μ.real {x} ^ 2 ≤ Real.exp (-M) + 4 / M ^ 2 * M := hb.trans (by gcongr)
      _ = Real.exp (-M) + 4 * (1 / M) := by field_simp
      _ ≤ Real.exp (-(n + 1)) + 4 * (1 / (n + 1)) := by gcongr
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(n + 1)) + 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ ↦ Real.exp (-(n + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using he.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4)
  exact le_antisymm (ge_of_tendsto' hlim hle) (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- A law with a triplet whose Gaussian variance vanishes and whose Lévy measure is finite has an
atom. -/
private theorem HasLevyTriplet.exists_measure_singleton_ne_zero (h : HasLevyTriplet μ T)
    (hσ : T.gaussVar = 0) (hν : T.levyMeasure univ ≠ ∞) : ∃ x, μ {x} ≠ 0 := by
  -- `|φ(t)| ≥ exp (-2 ν(ℝ))` for every `t`, so the squared atoms sum to at least `exp (-4 ν(ℝ))`.
  have := h.isProbabilityMeasure
  have : IsFiniteMeasure T.levyMeasure := ⟨hν.lt_top⟩
  have hc (t : ℝ) : Real.exp (-(2 * T.levyMeasure.real univ)) ≤ ‖charFun μ t‖ := by
    have h2 : ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure ≤ ∫ _, (2 : ℝ) ∂T.levyMeasure :=
      integral_mono (T.integrable_one_sub_cos_mul t) (integrable_const 2)
        fun x ↦ by linarith [Real.neg_one_le_cos (t * x)]
    rw [integral_const, smul_eq_mul] at h2
    rw [h.norm_charFun, T.re_exponent, hσ]
    exact Real.exp_le_exp.2 (by simp only [NNReal.coe_zero, zero_mul, zero_div, zero_add]; linarith)
  have hsq := sq_le_tsum_measureReal_singleton_sq_of_le_norm_charFun μ (Real.exp_pos _).le hc
  by_contra! hall
  rw [(Measure.tsum_measureReal_singleton_sq_eq_zero_iff μ).2 hall] at hsq
  exact (pow_pos (Real.exp_pos _) 2).not_ge hsq

/-- **Doeblin's criterion.** A law with Lévy–Khintchine triplet `T = (b, σ², ν)` has no atoms if and
only if its Gaussian variance `σ²` is positive or its Lévy measure `ν` is infinite. -/
theorem HasLevyTriplet.forall_measure_singleton_eq_zero_iff (h : HasLevyTriplet μ T) :
    (∀ x, μ {x} = 0) ↔ (0 < T.gaussVar ∨ T.levyMeasure univ = ∞) := by
  have := h.isProbabilityMeasure
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · by_contra! hT
    obtain ⟨x, hx⟩ := h.exists_measure_singleton_ne_zero (nonpos_iff_eq_zero.1 hT.1) hT.2
    exact hx (hμ x)
  · rintro (hσ | hν)
    · exact h.measure_singleton_eq_zero_of_gaussVar_pos hσ
    · exact (Measure.tsum_measureReal_singleton_sq_eq_zero_iff μ).1
        (h.tsum_measureReal_singleton_sq_eq_zero hν)

end TauCeti
