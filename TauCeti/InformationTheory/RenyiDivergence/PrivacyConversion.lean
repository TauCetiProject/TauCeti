/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# From Rényi divergence to `(ε, δ)`-differential privacy

For σ-finite measures `P` and `Q` and an order `α > 1`, a finite Rényi divergence `D_α(P ‖ Q)`
yields an explicit probability preservation inequality (Mironov, Proposition 10):
`P(A) ≤ (exp(D_α(P ‖ Q)) · Q(A))^((α - 1)/α)` for every set `A`.
Combined with a two-case threshold split, a bound `D_α(P ‖ Q) ≤ ρ` (with `ρ : ℝ≥0`) implies the
stronger maximum-form `(ε, δ)` inequality
`P(A) ≤ max (exp(ρ + log(1/δ)/(α - 1)) · Q(A)) δ`
and therefore the standard additive `(ε, δ)` conversion
`P(A) ≤ exp(ρ + log(1/δ)/(α - 1)) · Q(A) + δ` for every `δ > 0` (Mironov, Proposition 3).

Applying weighted AM-GM directly to probability preservation also yields the strictly tighter
Balle–Barthe–Gaboardi conversion
`P(A) ≤ exp(ρ + log((α - 1)/α) - (log δ + log α)/(α - 1)) · Q(A) + δ`
(Balle, Barthe and Gaboardi, Theorem 21), as well as the optimal `α`-parameterized envelope over
`α > 1` and the exact trade-off `c + 2 √(c log(1/δ))` for a linear Rényi curve `α ↦ c α`
(attained at `α* = 1 + √(log(1/δ) / c)` when `c > 0` and `0 < δ < 1`).

Finally, we define Rényi differential privacy `TauCeti.IsRenyiDP` for an arbitrary adjacency
relation and prove its basic properties (monotonicity in `ε`, constant mechanisms, impossibility
for distinct Dirac releases) and conversion to `(ε, δ)`-differential privacy.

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
  `TauCeti.measureReal_le_tight_of_renyiDiv_le`: the tighter Balle–Barthe–Gaboardi conversion.
* `TauCeti.measureReal_le_exp_iInf_of_forall_renyiDiv_le`: optimal `α`-parameterized envelope.
* `TauCeti.iInf_linear_conversion`, `TauCeti.measureReal_le_of_forall_renyiDiv_le_mul`:
  optimal conversion exponent `c + 2 √(c log(1/δ))` for a linear Rényi divergence curve `α ↦ c α`.
* `TauCeti.IsRenyiDP.measureReal_le`: conversion from `(α, ε)`-Rényi differential privacy to
  `(ε + log(1/δ)/(α - 1), δ)`-differential privacy.

## References

* I. Mironov, *Rényi differential privacy*, IEEE CSF 2017, arXiv:1702.07476:
  Definition 4, p. 3; Proposition 3, p. 5; Proposition 10, p. 13.
* B. Balle, G. Barthe, and M. Gaboardi, *Hypothesis testing interpretations and Rényi differential
  privacy*, AISTATS 2020, arXiv:1905.09982: Theorem 21.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

section AbsoluteContinuityAndHellinger

variable {X : Type*} [MeasurableSpace X]

/-- For `α > 1` and σ-finite measures `P` and `Q`, finiteness of `renyiDiv α P Q` forces
absolute continuity `P ≪ Q`. -/
theorem absolutelyContinuous_of_renyiDiv_ne_top {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα : 1 < α) (h : renyiDiv α P Q ≠ ∞) : P ≪ Q := by
  by_contra hPQ
  exact h (renyiDiv_eq_top_of_not_absolutelyContinuous hα hPQ)

/-- For `α > 1` and any measures `P` and `Q` with finite Rényi divergence, the Hellinger integral
is bounded above by `exp((α - 1) D_α(P ‖ Q))`. Unlike `hellingerIntegral_eq_ofReal_exp`, this
bound does not require `P` and `Q` to be probability measures because `ENNReal.ofReal` truncates
negative values upward to `0`. -/
theorem hellingerIntegral_le_ofReal_exp {P Q : Measure X} {α : ℝ} (hα : 1 < α)
    (h : renyiDiv α P Q ≠ ∞) :
    hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α P Q).toReal)) := by
  obtain ⟨h0, htop⟩ := renyiDiv_ne_top_iff.mp h
  have hD : renyiDiv α P Q =
      ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1)) :=
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop
  have hle : Real.log (hellingerIntegral α P Q).toReal / (α - 1) ≤ (renyiDiv α P Q).toReal := by
    rw [hD, ENNReal.toReal_ofReal']
    exact le_max_left _ 0
  have hlog : Real.log (hellingerIntegral α P Q).toReal ≤ (α - 1) * (renyiDiv α P Q).toReal := by
    rwa [div_le_iff₀ (sub_pos.mpr hα), mul_comm] at hle
  calc hellingerIntegral α P Q
      = ENNReal.ofReal (hellingerIntegral α P Q).toReal := (ENNReal.ofReal_toReal htop).symm
    _ = ENNReal.ofReal (Real.exp (Real.log (hellingerIntegral α P Q).toReal)) := by
        rw [Real.exp_log (ENNReal.toReal_pos h0 htop)]
    _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α P Q).toReal)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hlog)

/-- If `α > 1` and `renyiDiv α P Q ≤ ρ` for `ρ : ℝ≥0`, then
`hellingerIntegral α P Q ≤ exp((α - 1) ρ)`. -/
theorem hellingerIntegral_le_ofReal_exp_of_renyiDiv_le {P Q : Measure X} {α : ℝ} (hα : 1 < α)
    {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) :
    hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ρ)) := by
  have hne : renyiDiv α P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hD
  refine (hellingerIntegral_le_ofReal_exp hα hne).trans (ENNReal.ofReal_le_ofReal ?_)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hD) (sub_pos.mpr hα).le)

end AbsoluteContinuityAndHellinger

section ProbabilityPreservation

variable {X : Type*} [MeasurableSpace X]

private lemma ofReal_exp_mul_rpow_one_div {α r : ℝ} :
    ENNReal.ofReal (Real.exp ((α - 1) * r)) ^ (1 / α) =
      ENNReal.ofReal (Real.exp r) ^ ((α - 1) / α) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul]
  congr 2
  ring

/-- Hölder's inequality gives `P(A) ≤ H_α(P, Q)^(1/α) · Q(A)^((α - 1)/α)` for every set `A`,
whenever `α > 1` and `P ≪ Q`. -/
theorem measure_le_hellingerIntegral_rpow_mul_rpow {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (hα : 1 < α) (hPQ : P ≪ Q) (A : Set X) :
    P A ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpq : α.HolderConjugate (α / (α - 1)) :=
    Real.holderConjugate_iff.mpr ⟨hα, by field_simp [hα0.ne', hα1.ne']; ring⟩
  set B := toMeasurable Q A
  have hB : MeasurableSet B := measurableSet_toMeasurable Q A
  calc P A
      ≤ P B := measure_mono (subset_toMeasurable Q A)
    _ = ∫⁻ x in B, P.rnDeriv Q x ∂Q := by
        rw [← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq P Q hPQ]
    _ = ∫⁻ x, (P.rnDeriv Q * fun _ : X ↦ (1 : ℝ≥0∞)) x ∂Q.restrict B := by simp
    _ ≤ (∫⁻ x in B, P.rnDeriv Q x ^ α ∂Q) ^ (1 / α) *
          (∫⁻ _ in B, (1 : ℝ≥0∞) ^ (α / (α - 1)) ∂Q) ^ (1 / (α / (α - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq (Q.restrict B) hpq
          (P.measurable_rnDeriv Q).aemeasurable aemeasurable_const
    _ ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α) := by
        rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hPQ), one_div_div]
        have h1 : ∫⁻ _ in B, (1 : ℝ≥0∞) ^ (α / (α - 1)) ∂Q = Q A := by simp [B]
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral B _) (one_div_nonneg.mpr hα0.le))
          zero_le

/-- **Probability preservation** (`ℝ≥0∞` form, Mironov, Proposition 10): for σ-finite measures
`P` and `Q`, `α > 1` with `renyiDiv α P Q ≠ ∞`, and any set `A`,
`P(A) ≤ (exp(D_α(P ‖ Q)) · Q(A))^((α - 1)/α)`. -/
theorem measure_le_rpow_of_renyiDiv_ne_top {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα : 1 < α) (hD : renyiDiv α P Q ≠ ∞) (A : Set X) :
    P A ≤ (ENNReal.ofReal (Real.exp (renyiDiv α P Q).toReal) * Q A) ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hθ : 0 ≤ (α - 1) / α := div_nonneg (sub_pos.mpr hα).le hα0.le
  have hPQ : P ≪ Q := absolutelyContinuous_of_renyiDiv_ne_top hα hD
  calc P A
      ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α) :=
        measure_le_hellingerIntegral_rpow_mul_rpow hα hPQ A
    _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α P Q).toReal)) ^ (1 / α) *
          Q A ^ ((α - 1) / α) :=
        mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hellingerIntegral_le_ofReal_exp hα hD)
          (one_div_nonneg.mpr hα0.le)) zero_le
    _ = (ENNReal.ofReal (Real.exp (renyiDiv α P Q).toReal) * Q A) ^ ((α - 1) / α) := by
        rw [ofReal_exp_mul_rpow_one_div, ENNReal.mul_rpow_of_nonneg _ _ hθ]

/-- **Probability preservation** (`ℝ≥0∞` bound form): for σ-finite measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, and any set `A`,
`P(A) ≤ (exp ρ · Q(A))^((α - 1)/α)`. -/
theorem measure_le_rpow_of_renyiDiv_le {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) (A : Set X) :
    P A ≤ (ENNReal.ofReal (Real.exp ρ) * Q A) ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hθ : 0 ≤ (α - 1) / α := div_nonneg (sub_pos.mpr hα).le hα0.le
  have hne : renyiDiv α P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hD
  refine (measure_le_rpow_of_renyiDiv_ne_top hα hne A).trans (ENNReal.rpow_le_rpow ?_ hθ)
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) zero_le
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hD

private lemma measureReal_le_rpow_of_measure_le {P Q : Measure X} [IsFiniteMeasure Q]
    {α r : ℝ} (hα : 1 < α) {A : Set X}
    (h : P A ≤ (ENNReal.ofReal (Real.exp r) * Q A) ^ ((α - 1) / α)) :
    P.real A ≤ (Real.exp r * Q.real A) ^ ((α - 1) / α) := by
  have hθ : 0 ≤ (α - 1) / α := div_nonneg (sub_pos.mpr hα).le (zero_lt_one.trans hα).le
  have hrhs : (ENNReal.ofReal (Real.exp r) * Q A) ^ ((α - 1) / α) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hθ
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A))
  calc P.real A
      = (P A).toReal := rfl
    _ ≤ ((ENNReal.ofReal (Real.exp r) * Q A) ^ ((α - 1) / α)).toReal :=
        ENNReal.toReal_mono hrhs h
    _ = (Real.exp r * Q.real A) ^ ((α - 1) / α) := by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
        rfl

/-- **Probability preservation** (`Measure.real` form, Mironov, Proposition 10): for σ-finite `P`,
finite `Q`, `α > 1` with `renyiDiv α P Q ≠ ∞`, and any set `A`,
`P.real A ≤ (exp(D_α(P ‖ Q)) · Q.real A)^((α - 1)/α)`. -/
theorem measureReal_le_rpow_of_renyiDiv_ne_top {P Q : Measure X} [SigmaFinite P]
    [IsFiniteMeasure Q] {α : ℝ} (hα : 1 < α) (hD : renyiDiv α P Q ≠ ∞) (A : Set X) :
    P.real A ≤ (Real.exp (renyiDiv α P Q).toReal * Q.real A) ^ ((α - 1) / α) :=
  measureReal_le_rpow_of_measure_le hα (measure_le_rpow_of_renyiDiv_ne_top hα hD A)

/-- **Probability preservation** (`Measure.real` bound form): for σ-finite `P`, finite `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, and any set `A`,
`P.real A ≤ (exp ρ · Q.real A)^((α - 1)/α)`. -/
theorem measureReal_le_rpow_of_renyiDiv_le {P Q : Measure X} [SigmaFinite P] [IsFiniteMeasure Q]
    {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) (A : Set X) :
    P.real A ≤ (Real.exp ρ * Q.real A) ^ ((α - 1) / α) :=
  measureReal_le_rpow_of_measure_le hα (measure_le_rpow_of_renyiDiv_le hα hD A)

end ProbabilityPreservation

section EpsilonDeltaConversion

variable {X : Type*} [MeasurableSpace X]

private lemma rpow_sub_one_div_le_max {α u δ : ℝ} (hα : 1 < α) (hu : 0 ≤ u) (hδ : 0 < δ) :
    u ^ ((α - 1) / α) ≤ max (Real.exp (Real.log (1 / δ) / (α - 1)) * u) δ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hθ : 0 ≤ (α - 1) / α := div_nonneg hα1.le hα0.le
  set t := δ ^ (α / (α - 1))
  rcases le_or_gt u t with hut | hut
  · refine le_max_of_le_right ?_
    calc u ^ ((α - 1) / α)
        ≤ t ^ ((α - 1) / α) := Real.rpow_le_rpow hu hut hθ
      _ = δ ^ ((α / (α - 1)) * ((α - 1) / α)) := (Real.rpow_mul hδ.le _ _).symm
      _ = δ := by rw [div_mul_div_cancel₀ hα1.ne', div_self hα0.ne', Real.rpow_one]
  · refine le_max_of_le_left ?_
    have ht0 : 0 < t := Real.rpow_pos_of_pos hδ _
    have hu0 : 0 < u := ht0.trans hut
    have hpow : δ ^ (1 / (α - 1)) ≤ u ^ (1 / α) := by
      have h1 : t ^ (1 / α) ≤ u ^ (1 / α) :=
        Real.rpow_le_rpow ht0.le hut.le (one_div_nonneg.mpr hα0.le)
      have hmul : α / (α - 1) * (1 / α) = 1 / (α - 1) := by field_simp [hα0.ne', hα1.ne']
      rwa [← Real.rpow_mul hδ.le, hmul] at h1
    have hexp : Real.exp (Real.log (1 / δ) / (α - 1)) = (δ ^ (1 / (α - 1)))⁻¹ := by
      rw [one_div, Real.log_inv, neg_div, Real.exp_neg, Real.rpow_def_of_pos hδ, mul_one_div]
    rw [hexp, inv_mul_eq_div]
    have hsplit : u ^ ((α - 1) / α) = u / u ^ (1 / α) := by
      have hsub : (α - 1) / α = 1 - 1 / α := by field_simp [hα0.ne']
      rw [hsub, Real.rpow_sub hu0, Real.rpow_one]
    rw [hsplit]
    exact div_le_div_of_nonneg_left hu0.le (Real.rpow_pos_of_pos hδ _) hpow

/-- **Maximum-form `(ε, δ)` conversion** (`Measure.real` form): for σ-finite `P`, finite `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A`,
`P.real A ≤ max (exp(ρ + log(1/δ)/(α - 1)) · Q.real A) δ`. -/
theorem measureReal_le_max_of_renyiDiv_le {P Q : Measure X} [SigmaFinite P] [IsFiniteMeasure Q]
    {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) :
    P.real A ≤ max (Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1)) * Q.real A) δ := by
  have hu : 0 ≤ Real.exp ρ * Q.real A := mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  have h := (measureReal_le_rpow_of_renyiDiv_le hα hD A).trans
    (rpow_sub_one_div_le_max hα hu hδ)
  rwa [Real.exp_add, mul_comm (Real.exp (ρ : ℝ)), mul_assoc]

/-- **From a Rényi bound to an `(ε, δ)` bound** (Mironov, Proposition 3): for σ-finite `P`,
finite `Q`, `α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A`,
`P.real A ≤ exp(ρ + log(1/δ)/(α - 1)) · Q.real A + δ`. Holds for every `δ > 0`, including
`δ ≥ 1`. -/
theorem measureReal_le_of_renyiDiv_le {P Q : Measure X} [SigmaFinite P] [IsFiniteMeasure Q]
    {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) :
    P.real A ≤ Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1)) * Q.real A + δ := by
  refine (measureReal_le_max_of_renyiDiv_le hα hD hδ A).trans (max_le ?_ ?_)
  · exact le_add_of_nonneg_right hδ.le
  · exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)

/-- **Maximum-form `(ε, δ)` conversion** (`ℝ≥0∞` form): for σ-finite measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A`,
`P A ≤ max (ENNReal.ofReal (exp(ρ + log(1/δ)/(α - 1))) · Q A) (ENNReal.ofReal δ)`. -/
theorem measure_le_max_of_renyiDiv_le {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) :
    P A ≤ max (ENNReal.ofReal (Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1))) * Q A)
      (ENNReal.ofReal δ) := by
  by_cases hQA : Q A = ∞
  · rw [hQA, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', max_eq_left le_top]
    exact le_top
  have hθ : 0 ≤ (α - 1) / α := div_nonneg (sub_pos.mpr hα).le (zero_lt_one.trans hα).le
  have hpow := measure_le_rpow_of_renyiDiv_le hα hD A
  have hrhs : (ENNReal.ofReal (Real.exp ρ) * Q A) ^ ((α - 1) / α) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hθ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQA)
  have hPA : P A ≠ ∞ := ne_top_of_le_ne_top hrhs hpow
  have hu : 0 ≤ Real.exp ρ * (Q A).toReal := mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hreal : (P A).toReal ≤
      max (Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1)) * (Q A).toReal) δ := by
    have h1 : (P A).toReal ≤ (Real.exp ρ * (Q A).toReal) ^ ((α - 1) / α) := by
      have := ENNReal.toReal_mono hrhs hpow
      rwa [← ENNReal.toReal_rpow, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    have h2 := h1.trans (rpow_sub_one_div_le_max hα hu hδ)
    rwa [Real.exp_add, mul_comm (Real.exp (ρ : ℝ)), mul_assoc]
  rw [← ENNReal.ofReal_toReal hPA, ← ENNReal.ofReal_toReal hQA,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_max]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Additive `(ε, δ)` conversion** (`ℝ≥0∞` form): for σ-finite measures `P` and `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A`,
`P A ≤ ENNReal.ofReal (exp(ρ + log(1/δ)/(α - 1))) · Q A + ENNReal.ofReal δ`. -/
theorem measure_le_of_renyiDiv_le {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) :
    P A ≤ ENNReal.ofReal (Real.exp ((ρ : ℝ) + Real.log (1 / δ) / (α - 1))) * Q A +
      ENNReal.ofReal δ :=
  (measure_le_max_of_renyiDiv_le hα hD hδ A).trans (max_le le_self_add le_add_self)

private lemma rpow_le_balleBartheGaboardi {α r ε q : ℝ} (hα : 1 < α) (hq : 0 ≤ q) :
    (Real.exp r * q) ^ ((α - 1) / α) ≤
      Real.exp ε * q + (1 - 1 / α) ^ α / (α - 1) * Real.exp ((α - 1) * (r - ε)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hw₁ : 0 < (α - 1) / α := div_pos hα1 hα0
  have hw₂ : 0 < 1 / α := one_div_pos.mpr hα0
  have hw : (α - 1) / α + 1 / α = 1 := by field_simp [hα0.ne']; ring
  set p₁ := Real.exp ε * q / ((α - 1) / α)
  set p₂ := (Real.exp r * ((α - 1) / α) / Real.exp ε) ^ (α - 1)
  have hp₁ : 0 ≤ p₁ := div_nonneg (mul_nonneg (Real.exp_pos _).le hq) hw₁.le
  have hp₂ : 0 ≤ p₂ := Real.rpow_nonneg
    (div_nonneg (mul_nonneg (Real.exp_pos _).le hw₁.le) (Real.exp_pos _).le) _
  have hgm : p₁ ^ ((α - 1) / α) * p₂ ^ (1 / α) = (Real.exp r * q) ^ ((α - 1) / α) := by
    have hp₂' : p₂ ^ (1 / α) = (Real.exp r * ((α - 1) / α) / Real.exp ε) ^ ((α - 1) / α) := by
      rw [← Real.rpow_mul (div_nonneg (mul_nonneg (Real.exp_pos _).le hw₁.le)
        (Real.exp_pos _).le), mul_one_div]
    rw [hp₂', ← Real.mul_rpow hp₁ (div_nonneg (mul_nonneg (Real.exp_pos _).le hw₁.le)
      (Real.exp_pos _).le)]
    congr 1
    simp only [p₁]
    field_simp [hα0.ne', hα1.ne', (Real.exp_pos ε).ne']
  have ham : (α - 1) / α * p₁ + 1 / α * p₂ =
      Real.exp ε * q + (1 - 1 / α) ^ α / (α - 1) * Real.exp ((α - 1) * (r - ε)) := by
    have h1 : (α - 1) / α * p₁ = Real.exp ε * q := mul_div_cancel₀ _ hw₁.ne'
    have hsub : 1 - 1 / α = (α - 1) / α := by field_simp [hα0.ne']
    have h2 : 1 / α * p₂ = (1 - 1 / α) ^ α / (α - 1) * Real.exp ((α - 1) * (r - ε)) := by
      have hexp : Real.exp r * ((α - 1) / α) / Real.exp ε =
          Real.exp (r - ε) * ((α - 1) / α) := by rw [Real.exp_sub]; ring
      rw [show p₂ = (Real.exp (r - ε) * ((α - 1) / α)) ^ (α - 1) by simp [p₂, hexp],
        Real.mul_rpow (Real.exp_pos _).le hw₁.le, ← Real.exp_mul, mul_comm (r - ε), hsub]
      have hpow : ((α - 1) / α) ^ α = ((α - 1) / α) ^ (α - 1) * ((α - 1) / α) := by
        rw [← Real.rpow_add_one hw₁.ne', sub_add_cancel]
      rw [hpow]
      field_simp [hα0.ne', hα1.ne']
    rw [h1, h2]
  rw [← hgm, ← ham]
  exact Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp₁ hp₂ hw

/-- **Balle–Barthe–Gaboardi `(ε, δ(ε))` profile** (Theorem 21): for σ-finite `P`, finite `Q`,
`α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, any real `ε`, and any set `A`,
`P.real A ≤ exp ε · Q.real A + (1 - 1/α)^α / (α - 1) · exp((α - 1)(ρ - ε))`. -/
theorem measureReal_le_exp_mul_add_of_renyiDiv_le {P Q : Measure X} [SigmaFinite P]
    [IsFiniteMeasure Q] {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ)
    (ε : ℝ) (A : Set X) :
    P.real A ≤ Real.exp ε * Q.real A +
      (1 - 1 / α) ^ α / (α - 1) * Real.exp ((α - 1) * ((ρ : ℝ) - ε)) :=
  (measureReal_le_rpow_of_renyiDiv_le hα hD A).trans
    (rpow_le_balleBartheGaboardi hα measureReal_nonneg)

/-- **Balle–Barthe–Gaboardi tight `(ε(δ), δ)` conversion** (Theorem 21): for σ-finite `P`,
finite `Q`, `α > 1`, `ρ : ℝ≥0` with `renyiDiv α P Q ≤ ρ`, `δ > 0`, and any set `A`,
`P.real A ≤ exp(ρ + log((α - 1)/α) - (log δ + log α)/(α - 1)) · Q.real A + δ`. -/
theorem measureReal_le_tight_of_renyiDiv_le {P Q : Measure X} [SigmaFinite P] [IsFiniteMeasure Q]
    {α : ℝ} (hα : 1 < α) {ρ : ℝ≥0} (hD : renyiDiv α P Q ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (A : Set X) :
    P.real A ≤
      Real.exp ((ρ : ℝ) + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1)) *
        Q.real A + δ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hθ : 0 < (α - 1) / α := div_pos hα1 hα0
  set ε := (ρ : ℝ) + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1)
  have h := measureReal_le_exp_mul_add_of_renyiDiv_le hα hD ε A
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

/-- The Balle–Barthe–Gaboardi conversion exponent is strictly smaller than Mironov's exponent
`ρ + log(1/δ)/(α - 1)` for every `α > 1`, `ρ : ℝ≥0`, and `δ : ℝ`. -/
theorem tight_conversion_lt_mironov {α : ℝ} (hα : 1 < α) (ρ : ℝ≥0) (δ : ℝ) :
    (ρ : ℝ) + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1) <
      (ρ : ℝ) + Real.log (1 / δ) / (α - 1) := by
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

/-- For fixed `α > 1` and `ρ : ℝ≥0`, the conversion privacy budget `δ ↦ ρ + log(1/δ)/(α - 1)`
is antitone on `(0, ∞)`. -/
theorem antitoneOn_conversion_eps {α : ℝ} (hα : 1 < α) (ρ : ℝ≥0) :
    AntitoneOn (fun δ : ℝ ↦ (ρ : ℝ) + Real.log (1 / δ) / (α - 1)) (Set.Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hle
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hdiv : 1 / δ₂ ≤ 1 / δ₁ := one_div_le_one_div_of_le hδ₁ hle
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right (Real.log_le_log (one_div_pos.mpr hδ₂) hdiv) hα1.le)

/-- **Optimal `α`-parameterized conversion envelope**: if `renyiDiv α P Q ≤ ρ α` for every
`α > 1`, then for every `δ > 0` and any set `A`,
`P.real A ≤ exp(⨅ α > 1, (ρ α + log(1/δ)/(α - 1))) · Q.real A + δ`. -/
theorem measureReal_le_exp_iInf_of_forall_renyiDiv_le {P Q : Measure X} [SigmaFinite P]
    [IsFiniteMeasure Q] {ρ : ℝ → ℝ≥0} (hD : ∀ α, 1 < α → renyiDiv α P Q ≤ ρ α)
    {δ : ℝ} (hδ0 : 0 < δ) (A : Set X) :
    P.real A ≤
      Real.exp (⨅ α : Set.Ioi (1 : ℝ), ((ρ α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1))) *
        Q.real A + δ := by
  rcases le_or_gt (P.real A) δ with hle | hlt
  · exact hle.trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le measureReal_nonneg))
  have hQ0 : 0 < Q.real A := by
    by_contra hQ
    have hQeq : Q.real A = 0 := le_antisymm (not_lt.mp hQ) measureReal_nonneg
    have h2 := measureReal_le_of_renyiDiv_le (by norm_num : (1 : ℝ) < 2)
      (hD 2 (by norm_num)) hδ0 A
    rw [hQeq, mul_zero, zero_add] at h2
    linarith
  have hpos : 0 < (P.real A - δ) / Q.real A := div_pos (sub_pos.mpr hlt) hQ0
  have hlog_le : Real.log ((P.real A - δ) / Q.real A) ≤
      ⨅ α : Set.Ioi (1 : ℝ), ((ρ α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1)) := by
    refine le_ciInf fun ⟨α, hα⟩ ↦ ?_
    have hbound := measureReal_le_of_renyiDiv_le hα (hD α hα) hδ0 A
    have hdiv : (P.real A - δ) / Q.real A ≤ Real.exp ((ρ α : ℝ) + Real.log (1 / δ) / (α - 1)) :=
      (div_le_iff₀ hQ0).mpr (by linarith)
    exact (Real.log_le_log hpos hdiv).trans_eq (Real.log_exp _)
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hpos, div_le_iff₀ hQ0] at hexp
  linarith

/-- Lower bound for optimizing a linear Rényi divergence curve `α ↦ c α` over `α > 1`:
`c + 2 √(c log(1/δ)) ≤ c α + log(1/δ)/(α - 1)` whenever `c ≥ 0`, `0 < δ ≤ 1`, and `α > 1`. -/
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

/-- For `c > 0` and `0 < δ < 1`, the optimal order `α* = 1 + √(log(1/δ) / c)` lies in `(1, ∞)`
and attains the value `c + 2 √(c log(1/δ))`. -/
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

/-- Exact infimum of `α ↦ c α + log(1/δ)/(α - 1)` over `α > 1`: for `c ≥ 0` and `0 < δ ≤ 1`,
it equals `c + 2 √(c log(1/δ))`. -/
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

/-- **Conversion for a linear Rényi divergence curve**: if `renyiDiv α P Q ≤ c α` for every
`α > 1` (as for the Gaussian mechanism), then for `c ≥ 0`, `0 < δ ≤ 1`, and any set `A`,
`P.real A ≤ exp(c + 2 √(c log(1/δ))) · Q.real A + δ`. -/
theorem measureReal_le_of_forall_renyiDiv_le_mul {P Q : Measure X} [SigmaFinite P]
    [IsFiniteMeasure Q] {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ α : ℝ, 1 < α → renyiDiv α P Q ≤ ENNReal.ofReal (c * α))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (A : Set X) :
    P.real A ≤ Real.exp (c + 2 * Real.sqrt (c * Real.log (1 / δ))) * Q.real A + δ := by
  have h := measureReal_le_exp_iInf_of_forall_renyiDiv_le
    (ρ := fun α ↦ Real.toNNReal (c * α)) (fun α hα ↦ hD α hα) hδ0 A
  have heq : (⨅ α : Set.Ioi (1 : ℝ),
        ((Real.toNNReal (c * (α : ℝ)) : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1))) =
      ⨅ α : Set.Ioi (1 : ℝ), (c * (α : ℝ) + Real.log (1 / δ) / ((α : ℝ) - 1)) := by
    congr 1
    ext ⟨α, hα⟩
    rw [Real.coe_toNNReal _ (mul_nonneg hc (zero_le_one.trans hα.le))]
  rwa [heq, iInf_linear_conversion hc hδ0 hδ1] at h

end OrderOptimization

section RenyiDP

variable {𝒟 Y : Type*} [MeasurableSpace Y]

/-- A mechanism `M : 𝒟 → Measure Y` satisfies `(α, ε)`-**Rényi differential privacy** with respect
to an adjacency relation `Adj : 𝒟 → 𝒟 → Prop` if `renyiDiv α (M D) (M D') ≤ ε` for every pair
of adjacent datasets `D` and `D'` (Mironov, Definition 4). -/
def IsRenyiDP (Adj : 𝒟 → 𝒟 → Prop) (M : 𝒟 → Measure Y) (α : ℝ) (ε : ℝ≥0) : Prop :=
  ∀ D D', Adj D D' → renyiDiv α (M D) (M D') ≤ ε

/-- Monotonicity of Rényi differential privacy in the privacy budget `ε`. -/
theorem IsRenyiDP.mono {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y} {α : ℝ} {ε₁ ε₂ : ℝ≥0}
    (hM : IsRenyiDP Adj M α ε₁) (hε : ε₁ ≤ ε₂) : IsRenyiDP Adj M α ε₂ :=
  fun D D' hAdj ↦ (hM D D' hAdj).trans (ENNReal.coe_le_coe.mpr hε)

/-- A constant mechanism releasing a fixed probability measure `ν` is `(α, 0)`-Rényi differentially
private for every order `α` and every adjacency relation. -/
theorem isRenyiDP_const (Adj : 𝒟 → 𝒟 → Prop) (ν : Measure Y) [IsProbabilityMeasure ν] (α : ℝ) :
    IsRenyiDP Adj (fun _ ↦ ν) α 0 := by
  intro D D' _
  simp

/-- Distinct Dirac masses on a measurable space with measurable singletons have infinite Rényi
divergence for every order `0 < α`, `α ≠ 1`. -/
theorem renyiDiv_dirac_of_ne [MeasurableSingletonClass Y] {x y : Y} (hxy : x ≠ y)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    renyiDiv α (Measure.dirac x) (Measure.dirac y) = ∞ := by
  rcases hα1.lt_or_gt with hlt | hgt
  · rw [renyiDiv_eq_top_iff_mutuallySingular hα0 hlt]
    refine ⟨{y}, measurableSet_singleton y, ?_, ?_⟩
    · simp [hxy]
    · simp
  · refine renyiDiv_eq_top_of_not_absolutelyContinuous hgt fun hac ↦ ?_
    have h0 : Measure.dirac y {x} = 0 := by simp [hxy.symm]
    have h1 := hac h0
    simp at h1

/-- Releasing the dataset itself as a Dirac mass is never `(α, ε)`-Rényi differentially private
for any order `0 < α`, `α ≠ 1`, and any `ε : ℝ≥0`, provided there exists an adjacent pair of
distinct datasets. -/
theorem not_isRenyiDP_dirac [MeasurableSingletonClass Y] {Adj : Y → Y → Prop}
    {x y : Y} (hAdj : Adj x y) (hxy : x ≠ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (ε : ℝ≥0) :
    ¬ IsRenyiDP Adj Measure.dirac α ε := by
  intro hM
  have h := hM x y hAdj
  rw [renyiDiv_dirac_of_ne hxy hα0 hα1] at h
  exact ENNReal.coe_ne_top (le_antisymm le_top h)

/-- On `Bool` with inequality as adjacency, the deterministic Dirac release is not `(α, ε)`-Rényi
differentially private for any order `0 < α`, `α ≠ 1`, and any `ε : ℝ≥0`. -/
theorem not_isRenyiDP_dirac_bool {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (ε : ℝ≥0) :
    ¬ IsRenyiDP (· ≠ ·) (Measure.dirac : Bool → Measure Bool) α ε :=
  not_isRenyiDP_dirac (by decide : true ≠ false) (by decide : true ≠ false) hα0 hα1 ε

/-- **Maximum-form conversion for Rényi differential privacy**: if `M` is `(α, ε)`-Rényi
differentially private with `α > 1`, then for adjacent `D`, `D'` (with `M D` σ-finite and `M D'`
finite), every `δ > 0`, and every set `A`,
`(M D).real A ≤ max (exp(ε + log(1/δ)/(α - 1)) · (M D').real A) δ`. -/
theorem IsRenyiDP.measureReal_le_max {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y}
    {α : ℝ} {ε : ℝ≥0} (hM : IsRenyiDP Adj M α ε) (hα : 1 < α)
    {D D' : 𝒟} [SigmaFinite (M D)] [IsFiniteMeasure (M D')] (hAdj : Adj D D')
    {δ : ℝ} (hδ : 0 < δ) (A : Set Y) :
    (M D).real A ≤ max (Real.exp ((ε : ℝ) + Real.log (1 / δ) / (α - 1)) * (M D').real A) δ :=
  measureReal_le_max_of_renyiDiv_le hα (hM D D' hAdj) hδ A

/-- **Conversion from Rényi DP to `(ε, δ)`-DP** (Mironov, Proposition 3): if `M` is
`(α, ε)`-Rényi differentially private with `α > 1`, then for adjacent `D`, `D'` (with `M D`
σ-finite and `M D'` finite), every `δ > 0`, and every set `A`,
`(M D).real A ≤ exp(ε + log(1/δ)/(α - 1)) · (M D').real A + δ`. -/
theorem IsRenyiDP.measureReal_le {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y}
    {α : ℝ} {ε : ℝ≥0} (hM : IsRenyiDP Adj M α ε) (hα : 1 < α)
    {D D' : 𝒟} [SigmaFinite (M D)] [IsFiniteMeasure (M D')] (hAdj : Adj D D')
    {δ : ℝ} (hδ : 0 < δ) (A : Set Y) :
    (M D).real A ≤ Real.exp ((ε : ℝ) + Real.log (1 / δ) / (α - 1)) * (M D').real A + δ :=
  measureReal_le_of_renyiDiv_le hα (hM D D' hAdj) hδ A

/-- **Tight Balle–Barthe–Gaboardi conversion for Rényi DP**: if `M` is `(α, ε)`-Rényi
differentially private with `α > 1`, then for adjacent `D`, `D'`, every `δ > 0`, and every `A`,
`(M D).real A ≤ exp(ε + log((α - 1)/α) - (log δ + log α)/(α - 1)) · (M D').real A + δ`. -/
theorem IsRenyiDP.measureReal_le_tight {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y}
    {α : ℝ} {ε : ℝ≥0} (hM : IsRenyiDP Adj M α ε) (hα : 1 < α)
    {D D' : 𝒟} [SigmaFinite (M D)] [IsFiniteMeasure (M D')] (hAdj : Adj D D')
    {δ : ℝ} (hδ : 0 < δ) (A : Set Y) :
    (M D).real A ≤
      Real.exp ((ε : ℝ) + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1)) *
        (M D').real A + δ :=
  measureReal_le_tight_of_renyiDiv_le hα (hM D D' hAdj) hδ A

/-- **Conversion for a linear Rényi DP curve**: if `M` is `(α, c α)`-Rényi differentially private
for every `α > 1` (with `c ≥ 0`), then for adjacent `D`, `D'`, every `0 < δ ≤ 1`, and every `A`,
`(M D).real A ≤ exp(c + 2 √(c log(1/δ))) · (M D').real A + δ`. -/
theorem measureReal_le_of_isRenyiDP_linear {Adj : 𝒟 → 𝒟 → Prop} {M : 𝒟 → Measure Y}
    {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ α : ℝ, 1 < α → IsRenyiDP Adj M α (Real.toNNReal (c * α)))
    {D D' : 𝒟} [SigmaFinite (M D)] [IsFiniteMeasure (M D')] (hAdj : Adj D D')
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (A : Set Y) :
    (M D).real A ≤
      Real.exp (c + 2 * Real.sqrt (c * Real.log (1 / δ))) * (M D').real A + δ :=
  measureReal_le_of_forall_renyiDiv_le_mul hc (fun α hα ↦ hM α hα D D' hAdj) hδ0 hδ1 A

end RenyiDP

section SharpnessChecks

private noncomputable def boolDensity (p : ℝ≥0∞) : Bool → ℝ≥0∞
  | true => p
  | false => 1 - p

private noncomputable def boolMeasure (p : ℝ≥0∞) : Measure Bool :=
  Measure.count.withDensity (boolDensity p)

private lemma boolMeasure_apply_singleton_true (p : ℝ≥0∞) :
    boolMeasure p {true} = p := by
  rw [boolMeasure, withDensity_apply _ (measurableSet_singleton true)]
  simp [boolDensity]

private lemma boolMeasure_apply_singleton_false (p : ℝ≥0∞) :
    boolMeasure p {false} = 1 - p := by
  rw [boolMeasure, withDensity_apply _ (measurableSet_singleton false)]
  simp [boolDensity]

private lemma boolMeasure_isProbability {p : ℝ≥0∞} (hp : p ≤ 1) :
    IsProbabilityMeasure (boolMeasure p) := by
  constructor
  rw [boolMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fintype]
  simp [boolDensity, add_tsub_cancel_of_le hp]

private lemma hellingerIntegral_boolMeasure {p q : ℝ≥0∞} (hp : p ≤ 1) (hq : q ≤ 1) (α : ℝ) :
    hellingerIntegral α (boolMeasure p) (boolMeasure q) =
      p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α) := by
  have : IsProbabilityMeasure (boolMeasure p) := boolMeasure_isProbability hp
  have : IsProbabilityMeasure (boolMeasure q) := boolMeasure_isProbability hq
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity
    (P := boolMeasure p) (Q := boolMeasure q) rfl rfl
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp [boolDensity]

private lemma hellingerIntegral_boolMeasure_ofReal {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (α : ℝ) :
    hellingerIntegral α (boolMeasure (ENNReal.ofReal p)) (boolMeasure (ENNReal.ofReal q)) =
      ENNReal.ofReal (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) := by
  have hp : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.mpr hp1.le
  have hq : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.mpr hq1.le
  have h1p : 1 - ENNReal.ofReal p = ENNReal.ofReal (1 - p) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp0.le]
  have h1q : 1 - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hq0.le]
  rw [hellingerIntegral_boolMeasure hp hq, h1p, h1q,
    ENNReal.ofReal_rpow_of_pos hp0, ENNReal.ofReal_rpow_of_pos hq0,
    ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hp1), ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hq1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hp1).le _),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hq0.le _))
      (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hp1).le _)
        (Real.rpow_nonneg (sub_pos.mpr hq1).le _))]

/-- Sharpness of `0 < δ` in `measureReal_le_of_renyiDiv_le`: at `δ = 0`, for `Ber(1/2)` and
`Ber(1/4)` at order `α = 2` with `ρ = log(4/3)` and `A = {true}`, the Rényi bound holds while the
conversion inequality fails (`1/2 > 1/3`). -/
example :
    let P := boolMeasure (ENNReal.ofReal (1 / 2))
    let Q := boolMeasure (ENNReal.ofReal (1 / 4))
    let ρ : ℝ≥0 := Real.toNNReal (Real.log (4 / 3))
    renyiDiv 2 P Q ≤ ρ ∧
      ¬ (P.real {true} ≤ Real.exp ((ρ : ℝ) + Real.log (1 / 0) / (2 - 1)) * Q.real {true} + 0) := by
  have hH : hellingerIntegral 2 (boolMeasure (ENNReal.ofReal (1 / 2)))
      (boolMeasure (ENNReal.ofReal (1 / 4))) = ENNReal.ofReal (4 / 3) := by
    rw [hellingerIntegral_boolMeasure_ofReal (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    congr 1
    norm_num
  have hD : renyiDiv 2 (boolMeasure (ENNReal.ofReal (1 / 2)))
      (boolMeasure (ENNReal.ofReal (1 / 4))) = Real.toNNReal (Real.log (4 / 3)) := by
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top
      (by rw [hH]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
      (by rw [hH]; exact ENNReal.ofReal_ne_top), hH,
      ENNReal.toReal_ofReal (by norm_num), show (2 - 1 : ℝ) = 1 by norm_num, div_one]
    rfl
  refine ⟨hD.le, ?_⟩
  simp only [measureReal_def, boolMeasure_apply_singleton_true,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), div_zero, Real.log_zero, zero_div,
    add_zero, Real.coe_toNNReal _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)),
    Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
  norm_num

/-- Sharpness of `0 ≤ ρ` (why `ρ : ℝ≥0` cannot be a negative real): for `P = Q = Ber(1/2)`,
`α = 2`, `ρ = -100`, `δ = 1/10`, and `A = {true}`, `renyiDiv 2 P P ≤ ENNReal.ofReal (-100)`
holds while the conversion inequality fails. -/
example :
    let P := boolMeasure (ENNReal.ofReal (1 / 2))
    renyiDiv 2 P P ≤ ENNReal.ofReal (-100) ∧
      ¬ (P.real {true} ≤
        Real.exp ((-100 : ℝ) + Real.log (1 / (1 / 10)) / (2 - 1)) * P.real {true} + 1 / 10) := by
  have : IsProbabilityMeasure (boolMeasure (ENNReal.ofReal (1 / 2))) :=
    boolMeasure_isProbability (ENNReal.ofReal_le_one.mpr (by norm_num))
  refine ⟨by rw [renyiDiv_self]; exact zero_le, ?_⟩
  simp only [measureReal_def, boolMeasure_apply_singleton_true,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_one_div,
    show (2 - 1 : ℝ) = 1 by norm_num, div_one, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 10)]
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
  have hH : hellingerIntegral 1 (Measure.dirac true) (Measure.dirac false) = 1 := by simp
  refine ⟨by
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by simp [hH]) (by simp [hH]), hH]
    simp, ?_⟩
  simp [measureReal_def]
  norm_num

/-- Sharpness of `1 < α` for an order `0 < α < 1`: for `P = Ber(1/2)`, `Q = dirac true`,
`α = 1/2`, `ρ = log 2`, and `δ = 1/4`, `renyiDiv (1/2) P Q = log 2`, yet `P.real {false} = 1/2`
exceeds `exp(...) · Q.real {false} + 1/4 = 1/4`. -/
example :
    let P := boolMeasure (ENNReal.ofReal (1 / 2))
    let Q := boolMeasure 1
    let ρ : ℝ≥0 := Real.toNNReal (Real.log 2)
    renyiDiv (1 / 2) P Q ≤ ρ ∧
      ¬ (P.real {false} ≤
        Real.exp ((ρ : ℝ) + Real.log (1 / (1 / 4)) / (1 / 2 - 1)) * Q.real {false} + 1 / 4) := by
  have hp : ENNReal.ofReal (1 / 2) ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  have hH : hellingerIntegral (1 / 2) (boolMeasure (ENNReal.ofReal (1 / 2))) (boolMeasure 1) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [hellingerIntegral_boolMeasure hp le_rfl, tsub_self,
      ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, add_zero, ENNReal.one_rpow, mul_one,
      ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have hD : renyiDiv (1 / 2) (boolMeasure (ENNReal.ofReal (1 / 2))) (boolMeasure 1) =
      Real.toNNReal (Real.log 2) := by
    have hpos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top
      (by rw [hH]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
      (by rw [hH]; exact ENNReal.ofReal_ne_top), hH, ENNReal.toReal_ofReal hpos.le,
      Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
    have hcalc : (2 : ℝ)⁻¹ * -Real.log 2 / (2⁻¹ - 1) = Real.log 2 := by ring
    rw [hcalc]
    rfl
  refine ⟨hD.le, ?_⟩
  have h1p : 1 - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  simp only [measureReal_def, boolMeasure_apply_singleton_false, tsub_self, ENNReal.toReal_zero,
    mul_zero, zero_add, h1p, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Sharpness of `[IsFiniteMeasure Q]` for the `Measure.real` conversion: for `P = dirac 0` and
the σ-finite (infinite) counting measure `Q = Measure.count` on `ℕ`, `renyiDiv 2 P Q = 0`, yet
`P.real univ = 1 > 1/2 = exp(log 2) · Q.real univ + 1/2`. -/
example :
    renyiDiv 2 (Measure.dirac (0 : ℕ)) Measure.count ≤ (0 : ℝ≥0) ∧
      ¬ ((Measure.dirac (0 : ℕ)).real Set.univ ≤
        Real.exp ((0 : ℝ) + Real.log (1 / (1 / 2)) / (2 - 1)) *
          (Measure.count : Measure ℕ).real Set.univ + 1 / 2) := by
  have hP : (Measure.dirac (0 : ℕ)) =
      Measure.count.withDensity (({0} : Set ℕ).indicator 1) := by
    ext s hs
    rw [Measure.dirac_apply' _ hs, withDensity_apply _ hs,
      setLIntegral_indicator (measurableSet_singleton 0)]
    by_cases h0 : (0 : ℕ) ∈ s
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h0)]
      simp [h0]
    · have hdisj : ({0} : Set ℕ) ∩ s = ∅ := by
        ext n
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact h0
      rw [hdisj]
      simp [h0]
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

/-- Concrete check of the optimal order trade-off for a Gaussian-like linear curve `α ↦ α / 2`
at `δ = 10⁻⁵`: minimizing `α / 2 + log(10⁵) / (α - 1)` over `α > 1` yields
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
