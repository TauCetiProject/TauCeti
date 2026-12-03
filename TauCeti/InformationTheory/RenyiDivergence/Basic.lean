/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Rényi divergence

For measures `P` and `Q` on a measurable space and a real order `α`, the *Rényi divergence*
`D_α(P ‖ Q)` is `log H / (α - 1)`, where `H` is the Hellinger integral `TauCeti.hellingerIntegral`
of order `α` of `P` and `Q`, with the natural logarithm; it is `∞` when `H` is `0` or `∞`. Its
values lie in `[0, ∞]`. Only the orders `0 < α`, `α ≠ 1` are meaningful: at `α = 1` the formula
divides by `0` and gives `0`, and at `α = 0` it gives `0` for every pair of probability measures.

At order `1/2` it is `-2 log` of the Hellinger affinity, at order `2` it is `log (1 + χ²)` with
`χ²` the chi-squared divergence, and the Kullback–Leibler divergence is its limit as `α → 1`
(not proved here). It is the divergence behind Rényi differential privacy.

## Main definitions

* `TauCeti.renyiDiv α P Q`: the Rényi divergence `D_α(P ‖ Q)` of order `α`.

## Main results

* `TauCeti.renyiDiv_eq_top_iff`: the divergence is `∞` exactly when the Hellinger integral is
  `0` or `∞`.
* `TauCeti.log_toReal_hellingerIntegral_div_nonneg`: for probability measures and `α ≥ 0` the
  real number `log H / (α - 1)` is never negative, so the definition loses nothing to truncation.
* `TauCeti.toReal_renyiDiv`: for probability measures and `α ≥ 0`, the identity
  `(renyiDiv α P Q).toReal = log H / (α - 1)`, and `TauCeti.hellingerIntegral_eq_ofReal_exp`
  recovers the Hellinger integral from a finite divergence.
* `TauCeti.renyiDiv_cond`: the divergence of a conditional law `Q[|A]` from `Q` is `-log Q(A)`
  for every order.
* `TauCeti.ofReal_one_sub_mul_renyiDiv`: the skew symmetry
  `(1 - α) D_α(P ‖ Q) = α D_{1-α}(Q ‖ P)` for `0 < α < 1`.
* `TauCeti.renyiDiv_eq_top_of_not_absolutelyContinuous`: for `α > 1` the divergence is `∞`
  unless `P ≪ Q`.
* `TauCeti.renyiDiv_eq_zero_iff`: for probability measures and an order `α`, the divergence
  vanishes exactly when `P = Q`.
* `TauCeti.renyiDiv_eq_top_iff_mutuallySingular`: for `0 < α < 1` the divergence of finite
  measures is `∞` exactly when they are mutually singular.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Definition 2, p. 4; Example 1, p. 1;
  Proposition 2, p. 11; Theorem 8, p. 8; Theorem 24, p. 15.
-/

public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {α : ℝ} {P Q : Measure X}

/-- The Rényi divergence `D_α(P ‖ Q)` of order `α`: `log H / (α - 1)` with `H` the Hellinger
integral `hellingerIntegral α P Q` and the natural logarithm, and `∞` when `H` is `0` or `∞`.
Only the orders `0 < α`, `α ≠ 1` are meaningful. -/
noncomputable def renyiDiv (α : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  if hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ then ∞
  else ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1))

/-- The defining formula of the Rényi divergence. -/
theorem renyiDiv_def (α : ℝ) (P Q : Measure X) :
    renyiDiv α P Q =
      if hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ then ∞
      else ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1)) :=
  (rfl)

/-- When the Hellinger integral is neither `0` nor `∞`, the Rényi divergence is
`log H / (α - 1)`, truncated at `0`. -/
theorem renyiDiv_of_ne_zero_of_ne_top (h0 : hellingerIntegral α P Q ≠ 0)
    (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1)) := by
  simp [renyiDiv_def, h0, htop]

/-- The Rényi divergence is `∞` exactly when the Hellinger integral is `0` or `∞`. -/
theorem renyiDiv_eq_top_iff :
    renyiDiv α P Q = ∞ ↔ hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ := by
  rw [renyiDiv_def]
  split_ifs with h <;> simp [h]

/-- For probability measures and `α ≥ 0`, the real number `log H / (α - 1)` is nonnegative, `H`
being the Hellinger integral of order `α`: `H ≤ 1` for `α ≤ 1` and `H ≥ 1` for `α ≥ 1`. -/
theorem log_toReal_hellingerIntegral_div_nonneg [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 ≤ α) : 0 ≤ Real.log (hellingerIntegral α P Q).toReal / (α - 1) := by
  by_cases htop : hellingerIntegral α P Q = ∞
  · simp [htop]
  rcases le_or_gt α 1 with hα1 | hα1
  · refine div_nonneg_of_nonpos (Real.log_nonpos ENNReal.toReal_nonneg ?_) (sub_nonpos.mpr hα1)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hellingerIntegral_le_one hα hα1)
  · refine div_nonneg (Real.log_nonneg ?_) (sub_pos.mpr hα1).le
    simpa using ENNReal.toReal_mono htop (one_le_hellingerIntegral (P := P) (Q := Q) hα1.le)

/-- For probability measures and `α ≥ 0`, the Rényi divergence, read as a real number, is
`log H / (α - 1)` with `H` the Hellinger integral of order `α`: by
`log_toReal_hellingerIntegral_div_nonneg` the truncation at `0` in the definition loses nothing.
When the divergence is `∞` both sides are `0`. -/
theorem toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα : 0 ≤ α) :
    (renyiDiv α P Q).toReal = Real.log (hellingerIntegral α P Q).toReal / (α - 1) := by
  by_cases h : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rcases h with h | h <;> simp [renyiDiv_def, h]
  obtain ⟨h0, htop⟩ := not_or.mp h
  rw [renyiDiv_of_ne_zero_of_ne_top h0 htop,
    ENNReal.toReal_ofReal (log_toReal_hellingerIntegral_div_nonneg hα)]

/-- For probability measures and `α ≥ 0`, a finite Rényi divergence determines the Hellinger
integral: `H = exp ((α - 1) D_α(P ‖ Q))`. -/
theorem hellingerIntegral_eq_ofReal_exp [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 ≤ α) (h : renyiDiv α P Q ≠ ∞) :
    hellingerIntegral α P Q = ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α P Q).toReal)) := by
  obtain ⟨h0, htop⟩ := not_or.mp (renyiDiv_eq_top_iff.not.mp h)
  rcases eq_or_ne α 1 with rfl | hα1
  · simp
  rw [toReal_renyiDiv hα, mul_div_cancel₀ _ (sub_ne_zero.mpr hα1),
    Real.exp_log (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]

/-- The Rényi divergence of a probability measure from itself is `0`, for every order. -/
@[simp]
theorem renyiDiv_self (α : ℝ) (P : Measure X) [IsProbabilityMeasure P] : renyiDiv α P P = 0 := by
  simp [renyiDiv_def]

/-- The Rényi divergence of the conditional law `Q[|A]` from a finite measure `Q` is `-log Q(A)`
for every order `α`, when `A` is measurable with `Q(A) ≠ 0`: the Hellinger integral is
`Q(A)^(1-α)`. -/
theorem renyiDiv_cond [IsFiniteMeasure Q] {A : Set X} (hA : MeasurableSet A) (hQA : Q A ≠ 0)
    (hα0 : 0 < α) (hα1 : α ≠ 1) :
    renyiDiv α Q[|A] Q = ENNReal.ofReal (-Real.log (Q.real A)) := by
  have hQA' : Q A ≠ ∞ := measure_ne_top Q A
  rw [renyiDiv_of_ne_zero_of_ne_top, hellingerIntegral_cond hA hQA hα0, ← ENNReal.toReal_rpow,
    Real.log_rpow (ENNReal.toReal_pos hQA hQA'), measureReal_def]
  · congr 1
    field_simp [sub_ne_zero.mpr hα1]
    ring
  · rw [hellingerIntegral_cond hA hQA hα0]
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hQA) hQA').ne'
  · rw [hellingerIntegral_cond hA hQA hα0]
    exact ENNReal.rpow_ne_top_of_ne_zero hQA hQA'

/-- Skew symmetry of the Rényi divergence: for `0 < α < 1`,
`(1 - α) D_α(P ‖ Q) = α D_{1-α}(Q ‖ P)`. -/
theorem ofReal_one_sub_mul_renyiDiv (hα0 : 0 < α) (hα1 : α < 1) :
    ENNReal.ofReal (1 - α) * renyiDiv α P Q = ENNReal.ofReal α * renyiDiv (1 - α) Q P := by
  have hH : hellingerIntegral (1 - α) Q P = hellingerIntegral α P Q :=
    hellingerIntegral_one_sub α Q P
  by_cases h : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [renyiDiv_eq_top_iff.mpr h, renyiDiv_eq_top_iff.mpr (by rwa [hH]),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα1)).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα0).ne']
  obtain ⟨h0, htop⟩ := not_or.mp h
  rw [renyiDiv_of_ne_zero_of_ne_top h0 htop,
    renyiDiv_of_ne_zero_of_ne_top (by rwa [hH]) (by rwa [hH]), hH,
    ← ENNReal.ofReal_mul (sub_pos.mpr hα1).le, ← ENNReal.ofReal_mul hα0.le, sub_sub_cancel_left]
  congr 1
  field_simp [sub_ne_zero.mpr hα1.ne, hα0.ne']
  ring

/-- For `α > 1`, the Rényi divergence is `∞` unless `P` is absolutely continuous with respect to
`Q`. The converse fails: a finite Hellinger integral is not implied by `P ≪ Q`. -/
theorem renyiDiv_eq_top_of_not_absolutelyContinuous [SigmaFinite P] [SigmaFinite Q]
    (hα : 1 < α) (hPQ : ¬P ≪ Q) : renyiDiv α P Q = ∞ :=
  renyiDiv_eq_top_iff.mpr (.inr (hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ))

/-- For probability measures and `α ≥ 0`, the Rényi divergence vanishes exactly when the
Hellinger integral is `1`. -/
theorem renyiDiv_eq_zero_iff_hellingerIntegral_eq_one [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hα : 0 ≤ α) : renyiDiv α P Q = 0 ↔ hellingerIntegral α P Q = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [renyiDiv_def, h]⟩
  rw [hellingerIntegral_eq_ofReal_exp hα (by simp [h]), h]
  simp

/-- Positivity of the Rényi divergence: for probability measures and an order `α`
(`0 < α`, `α ≠ 1`), `D_α(P ‖ Q) = 0` exactly when `P = Q`. -/
theorem renyiDiv_eq_zero_iff [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα0 : 0 < α)
    (hα1 : α ≠ 1) : renyiDiv α P Q = 0 ↔ P = Q := by
  rw [renyiDiv_eq_zero_iff_hellingerIntegral_eq_one hα0.le, hellingerIntegral_eq_one_iff hα0 hα1]

/-- For `0 < α < 1`, the Rényi divergence of finite measures is `∞` exactly when they are
mutually singular. -/
theorem renyiDiv_eq_top_iff_mutuallySingular [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hα0 : 0 < α) (hα1 : α < 1) : renyiDiv α P Q = ∞ ↔ P ⟂ₘ Q := by
  rw [renyiDiv_eq_top_iff, or_iff_left (hellingerIntegral_lt_top hα0.le hα1.le).ne,
    hellingerIntegral_eq_zero_iff hα0 hα1]

end TauCeti
