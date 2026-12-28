/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Measure.Real

/-!
# From Rényi divergence to `(ε, δ)`-differential privacy

For arbitrary measures `P` and `Q` and an order `α > 1`, a finite Rényi divergence `D_α(P ‖ Q)`
yields an explicit probability preservation inequality (Mironov, Proposition 10):
`P(A) ≤ (exp(D_α(P ‖ Q)) · Q(A))^((α - 1)/α)` for every set `A`.
Combined with a two-case threshold split, a bound `D_α(P ‖ Q) ≤ ρ` (with `ρ : ℝ≥0`) implies the
stronger maximum-form `(ε, δ)` inequality
`P(A) ≤ max (exp(ρ + log(1/δ)/(α - 1)) · Q(A)) δ`
and therefore the standard additive `(ε, δ)` conversion
`P(A) ≤ exp(ρ + log(1/δ)/(α - 1)) · Q(A) + δ` for every `δ > 0` (Mironov, Proposition 3).
The `ℝ≥0∞` forms hold without any finiteness assumption on `P`, `Q`, or `A`, and the `Measure.real`
forms require only event finiteness `Q A ≠ ∞`.

Applying Young's inequality directly to probability preservation also yields the strictly tighter
Balle et al. conversion
`P(A) ≤ exp(ρ + log((α - 1)/α) - (log δ + log α)/(α - 1)) · Q(A) + δ`
(Balle et al., Theorem 21). Optimizing over `α > 1` within Mironov's exponent family
`α ↦ ρ α + log(1/δ)/(α - 1)` produces a valid `(ε, δ)` bound for every `δ > 0` (matching the
mathematical infimum of Mironov's family whenever those exponents are bounded below, e.g., for
`0 < δ ≤ 1`), and for a linear Rényi curve `α ↦ c α` with `c ≥ 0` and `0 < δ ≤ 1` the exact infimum
within Mironov's family is `c + 2 √(c log(1/δ))` (attained at `α* = 1 + √(log(1/δ) / c)` when
`c > 0` and `0 < δ < 1`).

Finally, we define Rényi differential privacy `TauCeti.IsRenyiDP` for an arbitrary adjacency
relation and prove its basic properties (`isRenyiDP_iff`, monotonicity in `ε`, constant mechanisms,
impossibility for distinct Dirac releases) and conversion to `(ε, δ)`-differential privacy.

## Main definitions

* `TauCeti.IsRenyiDP`: `(α, ε)`-Rényi differential privacy of a mechanism `M : 𝒟 → Measure Y`
  with respect to an adjacency relation `Adj : 𝒟 → 𝒟 → Prop`.

## Main results

* `TauCeti.measure_le_rpow_of_renyiDiv_ne_top`, `TauCeti.measureReal_le_rpow_of_renyiDiv_ne_top`:
  probability preservation `P(A) ≤ (exp(D_α(P ‖ Q)) · Q(A))^((α - 1)/α)` for `α > 1`.
* `TauCeti.measureReal_le_max_of_renyiDiv_le`, `TauCeti.measure_le_max_of_renyiDiv_le`:
  stronger maximum-form `(ε, δ)` conversion.
* `TauCeti.measureReal_le_of_renyiDiv_le`, `TauCeti.measure_le_of_renyiDiv_le`:
  Mironov's `(ρ + log(1/δ)/(α - 1), δ)` conversion for `α > 1` and `δ > 0`.
* `TauCeti.measureReal_le_exp_mul_add_of_renyiDiv_le`,
  `TauCeti.measureReal_le_tight_of_renyiDiv_le`: the tighter Balle et al. conversion.
* `TauCeti.measureReal_le_exp_iInf_of_forall_renyiDiv_le`: valid `α`-parameterized conversion
  bound optimizing within Mironov's exponent family when bounded below.
* `TauCeti.iInf_linear_conversion`, `TauCeti.measureReal_le_of_forall_renyiDiv_le_mul`:
  exact Mironov-family infimum `c + 2 √(c log(1/δ))` for a linear Rényi divergence curve `α ↦ c α`.
* `TauCeti.isRenyiDP_iff`, `TauCeti.IsRenyiDP.measureReal_le`: characterization of `IsRenyiDP` and
  conversion from `(α, ε)`-Rényi differential privacy to `(ε + log(1/δ)/(α - 1), δ)`-differential
  privacy.

## References

* I. Mironov, *Rényi differential privacy*, IEEE CSF 2017, arXiv:1702.07476:
  Definition 4, p. 3; Proposition 3, p. 5; Proposition 10, p. 13.
* B. Balle, G. Barthe, M. Gaboardi, J. Hsu, and T. Sato, *Hypothesis testing interpretations and
  Rényi differential privacy*, AISTATS 2020, arXiv:1905.09982: Theorem 21.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

section ProbabilityPreservation

variable {X : Type*} [MeasurableSpace X]

/-- **Probability preservation** (`ℝ≥0∞` form, Mironov, Proposition 10): for arbitrary measures
`P` and `Q`, `α > 1` with `renyiDiv α P Q ≠ ∞`, and any set `A`,
`P(A) ≤ (exp(D_α(P ‖ Q)) · Q(A))^((α - 1)/α)`. -/
theorem measure_le_rpow_of_renyiDiv_ne_top {P Q : Measure X} {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv α P Q ≠ ∞) (A : Set X) :
    P A ≤ (ENNReal.ofReal (Real.exp (renyiDiv α P Q).toReal) * Q A) ^ ((α - 1) / α) := by
  obtain ⟨h0, htop⟩ := renyiDiv_ne_top_iff.mp hD
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hθ : 0 ≤ (α - 1) / α := div_nonneg (sub_pos.mpr hα).le hα0.le
  calc P A
      ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α) :=
        measure_le_hellingerIntegral_rpow_mul_rpow_of_ne_zero_ne_top hα.le h0 htop A
    _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α P Q).toReal)) ^ (1 / α) *
          Q A ^ ((α - 1) / α) :=
        mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hellingerIntegral_le_ofReal_exp hα hD)
          (one_div_nonneg.mpr hα0.le)) zero_le
    _ = (ENNReal.ofReal (Real.exp (renyiDiv α P Q).toReal) * Q A) ^ ((α - 1) / α) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ, ENNReal.ofReal_exp_rpow, ENNReal.ofReal_exp_rpow]
        congr 3
        ring

/-- **Probability preservation** (`ℝ≥0∞` bound form): for arbitrary measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, and any set `A`,
`P(A) ≤ (exp ρ · Q(A))^((α - 1)/α)`. -/
theorem measure_le_rpow_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0}
    (hD : renyiDiv α P Q ≤ ρ) (A : Set X) :
    P A ≤ (ENNReal.ofReal (Real.exp ρ) * Q A) ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hθ : 0 ≤ (α - 1) / α := div_nonneg (sub_pos.mpr hα).le hα0.le
  have hne : renyiDiv α P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hD
  refine (measure_le_rpow_of_renyiDiv_ne_top hα hne A).trans (ENNReal.rpow_le_rpow ?_ hθ)
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) zero_le
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hD

/-- **Probability preservation** (`Measure.real` form, Mironov, Proposition 10): for arbitrary
measures `P` and `Q`, `α > 1` with `renyiDiv α P Q ≠ ∞`, and any set `A` with `Q A ≠ ∞`,
`P.real A ≤ (exp(D_α(P ‖ Q)) · Q.real A)^((α - 1)/α)`. -/
theorem measureReal_le_rpow_of_renyiDiv_ne_top {P Q : Measure X} {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv α P Q ≠ ∞) (A : Set X) (hQA : Q A ≠ ∞ := by finiteness) :
    P.real A ≤ (Real.exp (renyiDiv α P Q).toReal * Q.real A) ^ ((α - 1) / α) :=
  Measure.measureReal_le_rpow_of_measure_le (Real.exp_pos _).le
    (div_nonneg (sub_pos.mpr hα).le (zero_lt_one.trans hα).le) hQA
    (measure_le_rpow_of_renyiDiv_ne_top hα hD A)

/-- **Probability preservation** (`Measure.real` bound form): for arbitrary measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, and any set `A` with `Q A ≠ ∞`,
`P.real A ≤ (exp ρ · Q.real A)^((α - 1)/α)`. -/
theorem measureReal_le_rpow_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0}
    (hD : renyiDiv α P Q ≤ ρ) (A : Set X) (hQA : Q A ≠ ∞ := by finiteness) :
    P.real A ≤ (Real.exp ρ * Q.real A) ^ ((α - 1) / α) :=
  Measure.measureReal_le_rpow_of_measure_le (Real.exp_pos _).le
    (div_nonneg (sub_pos.mpr hα).le (zero_lt_one.trans hα).le) hQA
    (measure_le_rpow_of_renyiDiv_le hα hD A)

end ProbabilityPreservation

section EpsilonDeltaConversion

variable {X : Type*} [MeasurableSpace X]

/-- **Maximum-form `(ε, δ)` conversion** (`Measure.real` form): for arbitrary measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A` with `Q A ≠ ∞`,
`P.real A ≤ max (exp(ρ + log(1/δ)/(α - 1)) · Q.real A) δ`. -/
theorem measureReal_le_max_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0}
    (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) (hQA : Q A ≠ ∞ := by finiteness) :
    P.real A ≤ max (Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1)) * Q.real A) δ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hθ0 : 0 ≤ (α - 1) / α := div_nonneg hα1.le hα0.le
  have hθ1 : (α - 1) / α ≤ 1 := (div_le_one hα0).mpr (by linarith)
  have hu : 0 ≤ Real.exp ρ * Q.real A := mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  set v := δ ^ (α / (α - 1))
  have hv_pow : v ^ ((α - 1) / α) = δ := by
    rw [← Real.rpow_mul hδ.le, div_mul_div_cancel₀ hα1.ne', div_self hα0.ne', Real.rpow_one]
  have hv_slope : v ^ ((α - 1) / α - 1) = Real.exp (Real.log (1 / δ) / (α - 1)) := by
    have hexp : α / (α - 1) * ((α - 1) / α - 1) = -(1 / (α - 1)) := by
      field_simp [hα0.ne', hα1.ne']
      ring
    rw [← Real.rpow_mul hδ.le, hexp, Real.rpow_def_of_pos hδ, one_div δ, Real.log_inv]
    congr 1
    ring
  have h := (measureReal_le_rpow_of_renyiDiv_le hα hD A hQA).trans
    (Real.rpow_le_max_rpow_rpow_sub_one_mul hθ0 hθ1 hu (Real.rpow_pos_of_pos hδ (α / (α - 1))))
  rw [hv_pow, hv_slope, max_comm, ← mul_assoc, ← Real.exp_add, add_comm _ (ρ : ℝ)] at h
  exact h

/-- **From a Rényi bound to an `(ε, δ)` bound** (Mironov, Proposition 3): for arbitrary measures
`P` and `Q`, `α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A` with
`Q A ≠ ∞`, `P.real A ≤ exp(ρ + log(1/δ)/(α - 1)) · Q.real A + δ`. Holds for every `δ > 0`,
including `δ ≥ 1`. -/
theorem measureReal_le_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0}
    (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) (hQA : Q A ≠ ∞ := by finiteness) :
    P.real A ≤ Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1)) * Q.real A + δ := by
  refine (measureReal_le_max_of_renyiDiv_le hα hD hδ A hQA).trans (max_le ?_ ?_)
  · exact le_add_of_nonneg_right hδ.le
  · exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)

/-- **Maximum-form `(ε, δ)` conversion** (`ℝ≥0∞` form): for arbitrary measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A`,
`P A ≤ max (ENNReal.ofReal (exp(ρ + log(1/δ)/(α - 1))) · Q A) (ENNReal.ofReal δ)`. -/
theorem measure_le_max_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0}
    (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) :
    P A ≤ max (ENNReal.ofReal (Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1))) * Q A)
      (ENNReal.ofReal δ) := by
  by_cases hQA : Q A = ∞
  · rw [hQA, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', max_eq_left le_top]
    exact le_top
  have hθ : 0 ≤ (α - 1) / α := div_nonneg (sub_pos.mpr hα).le (zero_lt_one.trans hα).le
  have hPA : P A ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hθ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQA))
    (measure_le_rpow_of_renyiDiv_le hα hD A)
  have hreal := measureReal_le_max_of_renyiDiv_le hα hD hδ A hQA
  rw [measureReal_def, measureReal_def] at hreal
  rw [← ENNReal.ofReal_toReal hPA, ← ENNReal.ofReal_toReal hQA,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_max]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Additive `(ε, δ)` conversion** (`ℝ≥0∞` form): for arbitrary measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A`,
`P A ≤ ENNReal.ofReal (exp(ρ + log(1/δ)/(α - 1))) · Q A + ENNReal.ofReal δ`. -/
theorem measure_le_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0}
    (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) :
    P A ≤ ENNReal.ofReal (Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1))) * Q A +
      ENNReal.ofReal δ :=
  (measure_le_max_of_renyiDiv_le hα hD hδ A).trans (max_le le_self_add le_add_self)

/-- **Balle et al. `(ε, δ(ε))` profile** (Theorem 21): for arbitrary measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, any real `ε`, and any set `A` with `Q A ≠ ∞`,
`P.real A ≤ exp ε · Q.real A + (1 - 1/α)^α / (α - 1) · exp((α - 1)(ρ - ε))`. -/
theorem measureReal_le_exp_mul_add_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α)
    {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) (ε : ℝ) (A : Set X) (hQA : Q A ≠ ∞ := by finiteness) :
    P.real A ≤ Real.exp ε * Q.real A +
      (1 - 1 / α) ^ α / (α - 1) * Real.exp ((α - 1) * ((ρ : ℝ) - ε)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hθ : 0 < (α - 1) / α := div_pos hα1 hα0
  have hpq : (α.conjExponent).HolderConjugate α := (Real.HolderConjugate.conjExponent hα).symm
  have hy := Real.mul_le_mul_rpow_add_div_mul_rpow
    (Real.rpow_nonneg (measureReal_nonneg (μ := Q) (s := A)) ((α - 1) / α))
    (Real.rpow_nonneg (Real.exp_pos (ρ : ℝ)).le ((α - 1) / α)) hpq (Real.exp_pos ε)
  refine (measureReal_le_rpow_of_renyiDiv_le hα hD A hQA).trans ?_
  rw [Real.mul_rpow (Real.exp_pos _).le measureReal_nonneg, mul_comm]
  refine hy.trans_eq ?_
  have hq : (Q.real A ^ ((α - 1) / α)) ^ α.conjExponent = Q.real A := by
    rw [← Real.rpow_mul measureReal_nonneg, Real.conjExponent,
      div_mul_div_cancel₀ hα0.ne', div_self hα1.ne', Real.rpow_one]
  have hr : (Real.exp (ρ : ℝ) ^ ((α - 1) / α)) ^ α = Real.exp ((α - 1) * (ρ : ℝ)) := by
    rw [← Real.rpow_mul (Real.exp_pos _).le, div_mul_cancel₀ _ hα0.ne', ← Real.exp_mul, mul_comm]
  have hc : (α.conjExponent * Real.exp ε) ^ (1 - α) / α * Real.exp ((α - 1) * (ρ : ℝ)) =
      (1 - 1 / α) ^ α / (α - 1) * Real.exp ((α - 1) * ((ρ : ℝ) - ε)) := by
    rw [Real.conjExponent, Real.mul_rpow (div_pos hα0 hα1).le (Real.exp_pos _).le,
      ← Real.exp_mul, ← neg_sub α 1, Real.rpow_neg (div_pos hα0 hα1).le,
      ← Real.inv_rpow (div_pos hα0 hα1).le, inv_div,
      show 1 - 1 / α = (α - 1) / α by field_simp [hα0.ne'],
      show ((α - 1) / α) ^ α = ((α - 1) / α) ^ (α - 1) * ((α - 1) / α) by
        rw [← Real.rpow_add_one hθ.ne', sub_add_cancel],
      show (α - 1) * ((ρ : ℝ) - ε) = -(α - 1) * ε + (α - 1) * (ρ : ℝ) by ring, Real.exp_add]
    field_simp [hα0.ne', hα1.ne']
  rw [hq, hr, hc]

/-- **Balle et al. tight `(ε(δ), δ)` conversion** (Theorem 21): for arbitrary measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A` with `Q A ≠ ∞`,
`P.real A ≤ exp(ρ + log((α - 1)/α) - (log δ + log α)/(α - 1)) · Q.real A + δ`. -/
theorem measureReal_le_tight_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0}
    (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) (hQA : Q A ≠ ∞ := by finiteness) :
    P.real A ≤
      Real.exp ((ρ : ℝ) + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1)) *
        Q.real A + δ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hθ : 0 < (α - 1) / α := div_pos hα1 hα0
  set ε := (ρ : ℝ) + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1)
  have h := measureReal_le_exp_mul_add_of_renyiDiv_le hα hD ε A hQA
  suffices (1 - 1 / α) ^ α / (α - 1) * Real.exp ((α - 1) * ((ρ : ℝ) - ε)) = δ by rwa [this] at h
  have hsub : 1 - 1 / α = (α - 1) / α := by field_simp [hα0.ne']
  have hexp_arg : (α - 1) * ((ρ : ℝ) - ε) =
      Real.log δ + Real.log α - (α - 1) * Real.log ((α - 1) / α) := by
    simp only [ε]
    field_simp [hα1.ne']
    ring
  rw [hsub, hexp_arg, Real.exp_sub, Real.exp_add, Real.exp_log hδ, Real.exp_log hα0,
    mul_comm (α - 1), ← Real.rpow_def_of_pos hθ]
  have hpow : ((α - 1) / α) ^ α = ((α - 1) / α) ^ (α - 1) * ((α - 1) / α) := by
    rw [← Real.rpow_add_one hθ.ne', sub_add_cancel]
  rw [hpow]
  have hrpos : ((α - 1) / α) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
  field_simp [hα0.ne', hα1.ne', hrpos]

/-- The Balle et al. conversion exponent is strictly smaller than Mironov's exponent
`ρ + log(1/δ)/(α - 1)` for every `α > 1`, `ρ : ℝ`, and `δ : ℝ`. -/
theorem tight_conversion_lt_mironov {α : ℝ} (hα : 1 < α) (ρ δ : ℝ) :
    ρ + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1) <
      ρ + Real.log (1 / δ) / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hlog_neg : Real.log ((α - 1) / α) < 0 :=
    Real.log_neg (div_pos hα1 hα0) ((div_lt_one hα0).mpr (by linarith))
  have hlog_pos : 0 < Real.log α / (α - 1) := div_pos (Real.log_pos hα) hα1
  rw [one_div, Real.log_inv, neg_div, add_div]
  linarith

end EpsilonDeltaConversion

section OrderOptimization

variable {X : Type*} [MeasurableSpace X]

/-- For fixed `α ≥ 1` and `ρ : ℝ`, the conversion privacy budget `δ ↦ ρ + log(1/δ)/(α - 1)`
is antitone on `(0, ∞)`. -/
theorem antitoneOn_conversion_eps {α : ℝ} (hα : 1 ≤ α) (ρ : ℝ) :
    AntitoneOn (fun δ : ℝ ↦ ρ + Real.log (1 / δ) / (α - 1)) (Set.Ioi 0) := by
  rcases hα.eq_or_lt with rfl | hα
  · intro _ _ _ _ _; simp
  intro δ₁ hδ₁ δ₂ hδ₂ hle
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hdiv : 1 / δ₂ ≤ 1 / δ₁ := one_div_le_one_div_of_le hδ₁ hle
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right (Real.log_le_log (one_div_pos.mpr hδ₂) hdiv) hα1.le)

/-- **Order-parameterized Mironov conversion bound**: for arbitrary measures `P` and `Q`, if
`renyiDiv α P Q ≤ ρ α` for every `α > 1`, then for every `δ > 0` and any set `A` with `Q A ≠ ∞`,
`P.real A ≤ exp(⨅ α > 1, (ρ α + log(1/δ)/(α - 1))) · Q.real A + δ`. When the Mironov exponent
family `α ↦ ρ α + log(1/δ)/(α - 1)` is bounded below (for instance whenever `0 < δ ≤ 1`), this
gives the optimal exponent within Mironov's family; for `δ > 1` the family may be unbounded below,
in which case the real `iInf` defaults to `0` while the inequality remains a valid bound. -/
theorem measureReal_le_exp_iInf_of_forall_renyiDiv_le {P Q : Measure X}
    {ρ : ℝ → ℝ≥0} (hD : ∀ α, 1 < α → renyiDiv α P Q ≤ ρ α)
    {δ : ℝ} (hδ0 : 0 < δ) (A : Set X) (hQA : Q A ≠ ∞ := by finiteness) :
    P.real A ≤
      Real.exp (⨅ α : Set.Ioi (1 : ℝ), ((ρ α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1))) *
        Q.real A + δ := by
  rcases le_or_gt (P.real A) δ with hle | hlt
  · exact hle.trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le measureReal_nonneg))
  have hQ0 : 0 < Q.real A := by
    by_contra hQ
    have hQeq : Q.real A = 0 := le_antisymm (not_lt.mp hQ) measureReal_nonneg
    have h2 := measureReal_le_of_renyiDiv_le (by norm_num : (1 : ℝ) < 2)
      (hD 2 (by norm_num)) hδ0 A hQA
    rw [hQeq, mul_zero, zero_add] at h2
    linarith
  have hpos : 0 < (P.real A - δ) / Q.real A := div_pos (sub_pos.mpr hlt) hQ0
  have hlog_le : Real.log ((P.real A - δ) / Q.real A) ≤
      ⨅ α : Set.Ioi (1 : ℝ), ((ρ α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1)) := by
    refine le_ciInf fun ⟨α, hα⟩ ↦ ?_
    have hbound := measureReal_le_of_renyiDiv_le hα (hD α hα) hδ0 A hQA
    have hdiv : (P.real A - δ) / Q.real A ≤ Real.exp ((ρ α : ℝ) + Real.log (1 / δ) / (α - 1)) :=
      (div_le_iff₀ hQ0).mpr (by linarith)
    exact (Real.log_le_log hpos hdiv).trans_eq (Real.log_exp _)
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hpos, div_le_iff₀ hQ0] at hexp
  linarith

/-- Lower bound for optimizing Mironov's exponent on a linear Rényi divergence curve `α ↦ c α`
over `α > 1`: `c + 2 √(c log(1/δ)) ≤ c α + log(1/δ)/(α - 1)` whenever `c ≥ 0`, `0 < δ ≤ 1`, and
`α > 1`. -/
theorem linear_conversion_lower_bound {c δ α : ℝ} (hc : 0 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1 < α) :
    c + 2 * Real.sqrt (c * Real.log (1 / δ)) ≤ c * α + Real.log (1 / δ) / (α - 1) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hsq : 0 ≤ (Real.sqrt (c * (α - 1)) - Real.sqrt (Real.log (1 / δ) / (α - 1))) ^ 2 :=
    sq_nonneg _
  have hm : Real.sqrt (c * (α - 1)) * Real.sqrt (Real.log (1 / δ) / (α - 1)) =
      Real.sqrt (c * Real.log (1 / δ)) := by
    rw [← Real.sqrt_mul (mul_nonneg hc hα1.le)]
    congr 1
    field_simp [hα1.ne']
  rw [sub_sq, Real.sq_sqrt (mul_nonneg hc hα1.le), Real.sq_sqrt (div_nonneg hL hα1.le),
    mul_assoc, hm] at hsq
  linarith

/-- For `c > 0` and `0 < δ < 1`, the order `α* = 1 + √(log(1/δ) / c)` lies in `(1, ∞)` and attains
the value `c + 2 √(c log(1/δ))` within Mironov's exponent family. -/
theorem linear_conversion_attained {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let αStar := 1 + Real.sqrt (Real.log (1 / δ) / c)
    1 < αStar ∧
      c * αStar + Real.log (1 / δ) / (αStar - 1) = c + 2 * Real.sqrt (c * Real.log (1 / δ)) := by
  have hL : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hsqrt : 0 < Real.sqrt (Real.log (1 / δ) / c) := Real.sqrt_pos.mpr (div_pos hL hc)
  refine ⟨by linarith, ?_⟩
  rw [add_sub_cancel_left]
  have h1 : c * Real.sqrt (Real.log (1 / δ) / c) = Real.sqrt (c * Real.log (1 / δ)) := by
    calc c * Real.sqrt (Real.log (1 / δ) / c)
        = Real.sqrt (c ^ 2) * Real.sqrt (Real.log (1 / δ) / c) := by rw [Real.sqrt_sq hc.le]
      _ = Real.sqrt (c ^ 2 * (Real.log (1 / δ) / c)) := (Real.sqrt_mul (sq_nonneg c) _).symm
      _ = Real.sqrt (c * Real.log (1 / δ)) := by congr 1; field_simp [hc.ne']
  have h2 : Real.log (1 / δ) / Real.sqrt (Real.log (1 / δ) / c) =
      Real.sqrt (c * Real.log (1 / δ)) := by
    calc Real.log (1 / δ) / Real.sqrt (Real.log (1 / δ) / c)
        = Real.sqrt (Real.log (1 / δ) ^ 2) / Real.sqrt (Real.log (1 / δ) / c) := by
          rw [Real.sqrt_sq hL.le]
      _ = Real.sqrt (Real.log (1 / δ) ^ 2 / (Real.log (1 / δ) / c)) :=
          (Real.sqrt_div (sq_nonneg _) _).symm
      _ = Real.sqrt (c * Real.log (1 / δ)) := by congr 1; field_simp [hL.ne', hc.ne']
  linarith

/-- Exact infimum of Mironov's exponent `α ↦ c α + log(1/δ)/(α - 1)` over `α > 1`: for `c ≥ 0`
and `0 < δ ≤ 1`, it equals `c + 2 √(c log(1/δ))`. -/
theorem iInf_linear_conversion {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (⨅ α : Set.Ioi (1 : ℝ), (c * (α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1))) =
      c + 2 * Real.sqrt (c * Real.log (1 / δ)) := by
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hbdd : BddBelow
      (Set.range fun α : Set.Ioi (1 : ℝ) ↦ c * (α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1)) := by
    refine ⟨c + 2 * Real.sqrt (c * Real.log (1 / δ)), ?_⟩
    rintro _ ⟨⟨α, hα⟩, rfl⟩
    exact linear_conversion_lower_bound hc hδ0 hδ1 hα
  refine le_antisymm ?_ (le_ciInf fun ⟨α, hα⟩ ↦ linear_conversion_lower_bound hc hδ0 hδ1 hα)
  rcases hc.eq_or_lt with rfl | hcpos
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set α : ℝ := 1 + (Real.log (1 / δ) + 1) / ε
    have hα : 1 < α := by linarith [div_pos (by linarith : 0 < Real.log (1 / δ) + 1) hε]
    refine (ciInf_le hbdd ⟨α, hα⟩).trans ?_
    simp only [zero_mul, zero_add, add_sub_cancel_left, Real.sqrt_zero, mul_zero, α]
    rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  rcases hδ1.eq_or_lt with rfl | hδlt
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set α : ℝ := 1 + ε / c
    have hα : 1 < α := by linarith [div_pos hε hcpos]
    refine (ciInf_le hbdd ⟨α, hα⟩).trans ?_
    simp only [div_one, Real.log_one, zero_div, add_zero, mul_zero, Real.sqrt_zero, α]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hcpos.ne']
  obtain ⟨hαStar, hEq⟩ := linear_conversion_attained hcpos hδ0 hδlt
  exact (ciInf_le hbdd ⟨1 + Real.sqrt (Real.log (1 / δ) / c), hαStar⟩).trans_eq hEq

/-- **Conversion for a linear Rényi divergence curve**: for arbitrary measures `P` and `Q`, if
`renyiDiv α P Q ≤ ENNReal.ofReal (c * α)` for every `α > 1` (as for the Gaussian mechanism), then
for `c ≥ 0`, `δ > 0`, and any set `A` with `Q A ≠ ∞`,
`P.real A ≤ exp(c + 2 √(c log(1/δ))) · Q.real A + δ`. For `0 < δ ≤ 1` the exponent is the exact
infimum of Mironov's family; for `δ > 1` the bound still holds (with `√(c log(1/δ)) = 0`). -/
theorem measureReal_le_of_forall_renyiDiv_le_mul {P Q : Measure X} {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ α : ℝ, 1 < α → renyiDiv α P Q ≤ ENNReal.ofReal (c * α))
    {δ : ℝ} (hδ0 : 0 < δ) (A : Set X) (hQA : Q A ≠ ∞ := by finiteness) :
    P.real A ≤ Real.exp (c + 2 * Real.sqrt (c * Real.log (1 / δ))) * Q.real A + δ := by
  have h := measureReal_le_exp_iInf_of_forall_renyiDiv_le
    (ρ := fun α ↦ Real.toNNReal (c * α))
    (fun α hα ↦ by rw [ENNReal.ofNNReal_toNNReal]; exact hD α hα) hδ0 A hQA
  have heq : (⨅ α : Set.Ioi (1 : ℝ),
        ((Real.toNNReal (c * (α : ℝ)) : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1))) =
      ⨅ α : Set.Ioi (1 : ℝ), (c * (α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1)) := by
    congr 1
    ext ⟨α, hα⟩
    rw [Real.coe_toNNReal _ (mul_nonneg hc (zero_le_one.trans hα.le))]
  rw [heq] at h
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · rwa [iInf_linear_conversion hc hδ0 hδ1] at h
  have hnotbdd : ¬ BddBelow (Set.range fun α : Set.Ioi (1 : ℝ) ↦
      c * (α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1)) := by
    rintro ⟨M, hM⟩
    have hLneg : Real.log (1 / δ) < 0 :=
      Real.log_neg (one_div_pos.mpr hδ0) ((div_lt_one hδ0).mpr hδ1)
    have hden : 0 < max (2 * c - M) 0 + 1 := by linarith [le_max_right (2 * c - M) 0]
    set t : ℝ := -Real.log (1 / δ) / (max (2 * c - M) 0 + 1)
    have ht0 : 0 < t := div_pos (neg_pos.mpr hLneg) hden
    set s : ℝ := min t 1
    have hs0 : 0 < s := lt_min ht0 zero_lt_one
    have hmem := hM ⟨⟨1 + s, Set.mem_Ioi.mpr (lt_add_of_pos_right 1 hs0)⟩, rfl⟩
    simp only [add_sub_cancel_left] at hmem
    have hcs : c * (1 + s) ≤ 2 * c := by nlinarith [min_le_right t 1]
    have hdiv : Real.log (1 / δ) / s ≤ Real.log (1 / δ) / t := by
      have := div_le_div_of_nonneg_left (neg_pos.mpr hLneg).le hs0 (min_le_left t 1)
      linarith [neg_div s (Real.log (1 / δ)), neg_div t (Real.log (1 / δ))]
    have hdivt : Real.log (1 / δ) / t = -(max (2 * c - M) 0 + 1) := by
      rw [div_eq_iff ht0.ne', mul_comm, mul_neg, div_mul_cancel₀ _ hden.ne', neg_neg]
    linarith [le_max_left (2 * c - M) 0]
  rw [Real.iInf_of_not_bddBelow hnotbdd] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    measureReal_nonneg) le_rfl)
  linarith [Real.sqrt_nonneg (c * Real.log (1 / δ))]

end OrderOptimization

section RenyiDP

variable {𝒟 Y : Type*} [MeasurableSpace Y]

/-- A mechanism `M : 𝒟 → Measure Y` satisfies `(α, ε)`-**Rényi differential privacy** with respect
to an adjacency relation `Adj : 𝒟 → 𝒟 → Prop` if `renyiDiv α (M D) (M D') ≤ ε` for every pair
of adjacent datasets `D` and `D'` (Mironov, Definition 4). -/
def IsRenyiDP (Adj : 𝒟 → 𝒟 → Prop) (M : 𝒟 → Measure Y) (α : ℝ) (ε : ℝ≥0) : Prop :=
  ∀ D D', Adj D D' → renyiDiv α (M D) (M D') ≤ ε

/-- Characterization of `(α, ε)`-Rényi differential privacy in terms of the Rényi divergence
between adjacent datasets. -/
theorem isRenyiDP_iff {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y} {α : ℝ} {ε : ℝ≥0} :
    IsRenyiDP Adj M α ε ↔ ∀ D D', Adj D D' → renyiDiv α (M D) (M D') ≤ ε :=
  Iff.rfl

/-- Monotonicity of Rényi differential privacy in the privacy budget `ε`. -/
theorem IsRenyiDP.mono {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y} {α : ℝ} {ε₁ ε₂ : ℝ≥0}
    (hM : IsRenyiDP Adj M α ε₁) (hε : ε₁ ≤ ε₂) : IsRenyiDP Adj M α ε₂ :=
  isRenyiDP_iff.mpr fun D D' hAdj ↦
    (isRenyiDP_iff.mp hM D D' hAdj).trans (ENNReal.coe_le_coe.mpr hε)

/-- A constant mechanism releasing a fixed probability measure `ν` is `(α, 0)`-Rényi differentially
private for every order `α` and every adjacency relation. -/
@[simp]
theorem isRenyiDP_const (Adj : 𝒟 → 𝒟 → Prop) (ν : Measure Y) [IsProbabilityMeasure ν] (α : ℝ) :
    IsRenyiDP Adj (fun _ ↦ ν) α 0 :=
  isRenyiDP_iff.mpr fun _ _ _ ↦ by simp

/-- Releasing the dataset itself as a Dirac mass is never `(α, ε)`-Rényi differentially private
for any order `0 < α`, `α ≠ 1`, and any `ε : ℝ≥0`, provided there exists an adjacent pair of
distinct datasets. -/
theorem not_isRenyiDP_dirac [MeasurableSingletonClass Y] {Adj : Y → Y → Prop}
    {x y : Y} (hAdj : Adj x y) (hxy : x ≠ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (ε : ℝ≥0) :
    ¬ IsRenyiDP Adj Measure.dirac α ε := by
  intro hM
  have h := isRenyiDP_iff.mp hM x y hAdj
  rw [renyiDiv_dirac_of_ne hxy hα0 hα1] at h
  exact ENNReal.coe_ne_top (le_antisymm le_top h)

/-- On `Bool` with inequality as adjacency, the deterministic Dirac release is not `(α, ε)`-Rényi
differentially private for any order `0 < α`, `α ≠ 1`, and any `ε : ℝ≥0`. -/
example {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (ε : ℝ≥0) :
    ¬ IsRenyiDP (· ≠ ·) (Measure.dirac : Bool → Measure Bool) α ε :=
  not_isRenyiDP_dirac (by decide : true ≠ false) (by decide : true ≠ false) hα0 hα1 ε

/-- **Maximum-form conversion for Rényi differential privacy**: if `M` is `(α, ε)`-Rényi
differentially private with `α > 1`, then for adjacent `D`, `D'`, every `δ > 0`, and every set `A`
with `(M D') A ≠ ∞`,
`(M D).real A ≤ max (exp(ε + log(1/δ)/(α - 1)) · (M D').real A) δ`. -/
theorem IsRenyiDP.measureReal_le_max {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y}
    {α : ℝ} {ε : ℝ≥0} (hM : IsRenyiDP Adj M α ε) (hα : 1 < α)
    {D D' : 𝒟} (hAdj : Adj D D') {δ : ℝ} (hδ : 0 < δ) (A : Set Y)
    (hA : (M D') A ≠ ∞ := by finiteness) :
    (M D).real A ≤ max (Real.exp ((ε : ℝ) + Real.log (1 / δ) / (α - 1)) * (M D').real A) δ :=
  measureReal_le_max_of_renyiDiv_le hα (isRenyiDP_iff.mp hM D D' hAdj) hδ A hA

/-- **Conversion from Rényi DP to `(ε, δ)`-DP** (Mironov, Proposition 3): if `M` is
`(α, ε)`-Rényi differentially private with `α > 1`, then for adjacent `D`, `D'`, every `δ > 0`,
and every set `A` with `(M D') A ≠ ∞`,
`(M D).real A ≤ exp(ε + log(1/δ)/(α - 1)) · (M D').real A + δ`. -/
theorem IsRenyiDP.measureReal_le {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y}
    {α : ℝ} {ε : ℝ≥0} (hM : IsRenyiDP Adj M α ε) (hα : 1 < α)
    {D D' : 𝒟} (hAdj : Adj D D') {δ : ℝ} (hδ : 0 < δ) (A : Set Y)
    (hA : (M D') A ≠ ∞ := by finiteness) :
    (M D).real A ≤ Real.exp ((ε : ℝ) + Real.log (1 / δ) / (α - 1)) * (M D').real A + δ :=
  measureReal_le_of_renyiDiv_le hα (isRenyiDP_iff.mp hM D D' hAdj) hδ A hA

/-- **Tight Balle et al. conversion for Rényi DP** (Theorem 21): if `M` is `(α, ε)`-Rényi
differentially private with `α > 1`, then for adjacent `D`, `D'`, every `δ > 0`, and every set `A`
with `(M D') A ≠ ∞`,
`(M D).real A ≤ exp(ε + log((α - 1)/α) - (log δ + log α)/(α - 1)) · (M D').real A + δ`. -/
theorem IsRenyiDP.measureReal_le_tight {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y}
    {α : ℝ} {ε : ℝ≥0} (hM : IsRenyiDP Adj M α ε) (hα : 1 < α)
    {D D' : 𝒟} (hAdj : Adj D D') {δ : ℝ} (hδ : 0 < δ) (A : Set Y)
    (hA : (M D') A ≠ ∞ := by finiteness) :
    (M D).real A ≤
      Real.exp ((ε : ℝ) + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1)) *
        (M D').real A + δ :=
  measureReal_le_tight_of_renyiDiv_le hα (isRenyiDP_iff.mp hM D D' hAdj) hδ A hA

/-- **Conversion for a linear Rényi DP curve**: if `M` is `(α, c α)`-Rényi differentially private
for every `α > 1` (with `c ≥ 0`), then for adjacent `D`, `D'`, every `δ > 0`, and every set `A`
with `(M D') A ≠ ∞`,
`(M D).real A ≤ exp(c + 2 √(c log(1/δ))) · (M D').real A + δ`. -/
theorem measureReal_le_of_isRenyiDP_linear {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y}
    {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ α : ℝ, 1 < α → IsRenyiDP Adj M α (Real.toNNReal (c * α)))
    {D D' : 𝒟} (hAdj : Adj D D') {δ : ℝ} (hδ0 : 0 < δ) (A : Set Y)
    (hA : (M D') A ≠ ∞ := by finiteness) :
    (M D).real A ≤
      Real.exp (c + 2 * Real.sqrt (c * Real.log (1 / δ))) * (M D').real A + δ :=
  measureReal_le_of_forall_renyiDiv_le_mul hc
    (fun α hα ↦ by
      rw [← ENNReal.ofNNReal_toNNReal]
      exact isRenyiDP_iff.mp (hM α hα) D D' hAdj)
    hδ0 A hA

end RenyiDP

section SharpnessChecks

open ProbabilityTheory
open scoped unitInterval

private lemma hellingerIntegral_bernoulliMeasure_bool (p q : I) (α : ℝ) :
    hellingerIntegral α (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal (p : ℝ) ^ α * ENNReal.ofReal (q : ℝ) ^ (1 - α) +
        ENNReal.ofReal (1 - (p : ℝ)) ^ α * ENNReal.ofReal (1 - (q : ℝ)) ^ (1 - α) := by
  have hdens (ρ : Measure Bool) : ρ = Measure.count.withDensity fun b ↦ ρ {b} := by
    rw [count_withDensity, ρ.sum_smul_dirac]
  have hcoe (r : I) : (unitInterval.toNNReal r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity (hdens _) (hdens _)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  simp [hcoe]

/-- Sharpness of `0 < δ` in `measureReal_le_of_renyiDiv_le`: at `δ = 0`, for `Ber(1/2)` and
`Ber(1/4)` at order `α = 2` with `ρ = log(4/3)` and `A = {true}`, the Rényi bound holds while the
conversion inequality fails (`1/2 > 1/3`). -/
example :
    let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
    let P := bernoulliMeasure true false p
    let Q := bernoulliMeasure true false q
    let ρ : ℝ≥0 := Real.toNNReal (Real.log (4 / 3))
    renyiDiv 2 P Q ≤ ρ ∧
      ¬ (P.real {true} ≤ Real.exp ((ρ : ℝ) + Real.log (1 / 0) / (2 - 1)) * Q.real {true} + 0) := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hH : hellingerIntegral 2 (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal (4 / 3) := by
    rw [hellingerIntegral_bernoulliMeasure_bool]
    simp only [p, q]
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
      ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    norm_num
  have hD : renyiDiv 2 (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      Real.toNNReal (Real.log (4 / 3)) := by
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top
      (by rw [hH]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
      (by rw [hH]; exact ENNReal.ofReal_ne_top), hH,
      ENNReal.toReal_ofReal (by norm_num), show (2 - 1 : ℝ) = 1 by norm_num, div_one,
      ENNReal.ofNNReal_toNNReal]
  refine ⟨hD.le, ?_⟩
  rw [bernoulliMeasure_real_apply_singleton_left p (by decide),
    bernoulliMeasure_real_apply_singleton_left q (by decide)]
  simp only [div_zero, Real.log_zero, zero_div, add_zero,
    Real.coe_toNNReal _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)),
    Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3), p, q]
  norm_num

/-- Sharpness of `0 ≤ ρ` (why `ρ : ℝ≥0` cannot be a negative real): for `P = Q = Ber(1/2)`,
`α = 2`, `ρ = -100`, `δ = 1/10`, and `A = {true}`, `renyiDiv 2 P P ≤ ENNReal.ofReal (-100)`
holds while the conversion inequality fails. -/
example :
    let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let P := bernoulliMeasure true false p
    renyiDiv 2 P P ≤ ENNReal.ofReal (-100) ∧
      ¬ (P.real {true} ≤
        Real.exp ((-100 : ℝ) + Real.log (1 / (1 / 10)) / (2 - 1)) * P.real {true} + 1 / 10) := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨by rw [renyiDiv_self]; exact zero_le, ?_⟩
  rw [bernoulliMeasure_real_apply_singleton_left p (by decide)]
  simp only [one_div_one_div, show (2 - 1 : ℝ) = 1 by norm_num, div_one, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 10), p]
  have hexp : Real.exp (-100 : ℝ) ≤ 1 / 101 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (100 : ℝ)])
  linarith

/-- Sharpness of `1 < α` at `α = 1`: `renyiDiv 1 P Q = 0` for distinct Dirac measures on `Bool`,
yet the conversion bound fails at `δ = 1/2`. -/
example :
    renyiDiv 1 (Measure.dirac true) (Measure.dirac false) ≤ (0 : ℝ≥0) ∧
      ¬ ((Measure.dirac true).real {true} ≤
        Real.exp ((0 : ℝ) + Real.log (1 / (1 / 2)) / (1 - 1)) *
          (Measure.dirac false).real {true} + 1 / 2) := by
  refine ⟨by simp, ?_⟩
  simp [measureReal_def]
  norm_num

/-- Sharpness of `1 < α` for an order `0 < α < 1`: for `P = Ber(1/2)`, `Q = dirac true`,
`α = 1/2`, `ρ = log 2`, and `δ = 1/4`, `renyiDiv (1/2) P Q = log 2`, yet `P.real {false} = 1/2`
exceeds `exp(...) · Q.real {false} + 1/4 = 1/4`. -/
example :
    let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let P := bernoulliMeasure true false p
    let Q := Measure.dirac true
    let ρ : ℝ≥0 := Real.toNNReal (Real.log 2)
    renyiDiv (1 / 2) P Q ≤ ρ ∧
      ¬ (P.real {false} ≤
        Real.exp ((ρ : ℝ) + Real.log (1 / (1 / 4)) / (1 / 2 - 1)) * Q.real {false} + 1 / 4) := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hH : hellingerIntegral (1 / 2) (bernoulliMeasure true false p) (Measure.dirac true) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [← bernoulliMeasure_one true false, hellingerIntegral_bernoulliMeasure_bool]
    simp only [Set.Icc.coe_one, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_one, ENNReal.one_rpow,
      mul_one, p]
    rw [ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, add_zero,
      ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have hD : renyiDiv (1 / 2) (bernoulliMeasure true false p) (Measure.dirac true) =
      Real.toNNReal (Real.log 2) := by
    have hpos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top
      (by rw [hH]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
      (by rw [hH]; exact ENNReal.ofReal_ne_top), hH, ENNReal.toReal_ofReal hpos.le,
      Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv,
      show (2 : ℝ)⁻¹ * -Real.log 2 / (2⁻¹ - 1) = Real.log 2 by ring, ENNReal.ofNNReal_toNNReal]
  refine ⟨hD.le, ?_⟩
  rw [bernoulliMeasure_real_apply_singleton_right p (by decide)]
  simp only [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton false),
    Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)), ENNReal.toReal_zero,
    mul_zero, zero_add, p]
  norm_num

/-- Sharpness of `Q A ≠ ∞` for the `Measure.real` conversion: for `P = dirac 0`,
`Q = Measure.count` on `ℕ`, and `A = Set.univ` (where `Q A = ∞`), `renyiDiv 2 P Q = 0`, yet
`P.real univ = 1 > 1/2 = exp(log 2) · Q.real univ + 1/2`. -/
example :
    renyiDiv 2 (Measure.dirac (0 : ℕ)) Measure.count ≤ (0 : ℝ≥0) ∧
      ¬ ((Measure.dirac (0 : ℕ)).real Set.univ ≤
        Real.exp ((0 : ℝ) + Real.log (1 / (1 / 2)) / (2 - 1)) *
          (Measure.count : Measure ℕ).real Set.univ + 1 / 2) := by
  have hP : Measure.dirac (0 : ℕ) = Measure.count.withDensity (({0} : Set ℕ).indicator 1) := by
    symm
    rw [withDensity_indicator_one (measurableSet_singleton 0), Measure.restrict_singleton]
    simp
  have hH : hellingerIntegral 2 (Measure.dirac (0 : ℕ)) Measure.count = 1 := by
    rw [hellingerIntegral_eq_lintegral_of_eq_withDensity hP withDensity_one.symm
      Measurable.of_discrete.aemeasurable aemeasurable_const]
    have heq : (fun x : ℕ ↦
          (({0} : Set ℕ).indicator 1 x) ^ (2 : ℝ) * (1 : ℕ → ℝ≥0∞) x ^ (1 - 2 : ℝ)) =
        ({0} : Set ℕ).indicator 1 := by
      ext x
      by_cases hx : x = 0 <;> simp [hx]
    rw [heq, lintegral_indicator (measurableSet_singleton 0)]
    simp
  refine ⟨by
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by simp [hH]) (by simp [hH]), hH]
    simp, ?_⟩
  simp [measureReal_def]
  norm_num

/-- Concrete check of the optimal Mironov-family order trade-off for a Gaussian-like linear curve
`α ↦ α / 2` at `δ = 10⁻⁵`: minimizing `α / 2 + log(10⁵) / (α - 1)` over `α > 1` yields
`1 / 2 + √(2 log(10⁵))` at `α* = 1 + √(2 log(10⁵))`. -/
example :
    (⨅ α : Set.Ioi (1 : ℝ), ((1 / 2 : ℝ) * (α : ℝ) + Real.log (1 / (10 : ℝ)⁻¹ ^ 5) /
        ((α : ℝ) - 1))) = 1 / 2 + Real.sqrt (2 * Real.log (10 ^ 5)) := by
  rw [iInf_linear_conversion (by norm_num) (by positivity) (by norm_num)]
  have hinv : (1 / ((10 : ℝ)⁻¹ ^ 5) : ℝ) = 10 ^ 5 := by norm_num
  rw [hinv]
  have h2 : 2 * Real.sqrt ((1 / 2 : ℝ) * Real.log (10 ^ 5)) =
      Real.sqrt (2 * Real.log (10 ^ 5)) := by
    calc 2 * Real.sqrt ((1 / 2 : ℝ) * Real.log (10 ^ 5))
        = Real.sqrt (2 ^ 2) * Real.sqrt ((1 / 2 : ℝ) * Real.log (10 ^ 5)) := by
          rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 ^ 2 * ((1 / 2 : ℝ) * Real.log (10 ^ 5))) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (2 * Real.log (10 ^ 5)) := by congr 1; ring
  rw [h2]

end SharpnessChecks

end TauCeti
