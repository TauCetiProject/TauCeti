/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.TruncationMoments

/-!
# `Lᵖ` bounds from shifted superlevel estimates between two measures

Let `ν₁` and `ν₂` be measures on `α` and let `U, g : α → ℝ≥0∞`. This file integrates the
*shifted superlevel estimate*: for all heights `t` and shifts `c`,

`(t - c) * ν₁ {t < U} ≤ ∫⁻ (g - c) ∂ν₂`,

with truncated subtraction on `ℝ≥0∞`. Doob's maximal inequality takes this form with weights:
for a nonnegative submartingale, `U` is the running maximum and `g` the terminal value, the
output measure `ν₁` carries a weight `w` and the input measure `ν₂` the supremum of its
conditional expectations. Choosing the shift `c = (1 - 1 / p) t` at each height gives, for
`1 < p < ∞`, the estimates with Doob's constant `p' = p / (p - 1)`:

* `‖U‖_{Lᵖ(ν₁)} ≤ p' ‖g‖_{Lᵖ(ν₂)}`;
* `‖U‖_{L^{p,∞}(ν₁)} ≤ ‖g‖_{Lᵖ(ν₂)}`, which also holds for `p = 1`;
* `‖U‖_{L^{p,∞}(ν₁)} ≤ p' ‖g‖_{L^{p,∞}(ν₂)}`.

Taking for the shift the essential bound of `g` gives `‖U‖_{L∞(ν₁)} ≤ ‖g‖_{L∞(ν₂)}`.

The superlevel estimate `t ν {t < U} ≤ ∫_{t < U} g dν` of
`TauCeti.MeasureTheory.Integral.Lebesgue.Superlevel` integrates `g` over the superlevel set of
`U` against the same measure, and Hölder's inequality absorbs the resulting moment of `U`. With
two different measures this absorption is not available. The shift replaces it: the right-hand
side no longer involves `U`, and the moments of `g` come from the moments of the truncations
`g - r` (`TauCeti.ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul` and
`TauCeti.lintegral_tsub_rpow_le_of_measure_lt_le`).

## Main statements

* `TauCeti.lintegral_rpow_le_of_forall_tsub_mul_measure_lt_le` and
  `TauCeti.eLpNorm_le_of_forall_tsub_mul_measure_lt_le`: the strong `Lᵖ` bound with constant
  `p / (p - 1)`.
* `TauCeti.eLorentzNorm_top_le_eLpNorm_of_forall_tsub_mul_measure_lt_le`: the weak-type bound
  with constant one, `1 ≤ p < ∞`.
* `TauCeti.eLorentzNorm_top_le_of_forall_tsub_mul_measure_lt_le`: the bound from weak `Lᵖ` to
  weak `Lᵖ` with constant `p / (p - 1)`.
* `TauCeti.eLpNorm_top_le_of_forall_tsub_mul_measure_lt_le`: the `L∞` bound with constant one.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 174–177.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {ν₁ ν₂ : Measure α} {U g : α → ℝ≥0∞} {p : ℝ}

/-- The estimate at one height, with the shift `(1 - 1 / p) t`. -/
private theorem ofReal_div_mul_measure_lt_le (hp : 1 ≤ p)
    (h : ∀ t c : ℝ≥0∞, (t - c) * ν₁ {x | t < U x} ≤ ∫⁻ x, (g x - c) ∂ν₂) {t : ℝ}
    (ht : 0 < t) :
    ENNReal.ofReal (t / p) * ν₁ {x | ENNReal.ofReal t < U x} ≤
      ∫⁻ x, (g x - ENNReal.ofReal ((p - 1) / p * t)) ∂ν₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hst : 0 ≤ (p - 1) / p * t := by
    have : 0 ≤ (p - 1) / p := div_nonneg (sub_nonneg.2 hp) hp0.le
    positivity
  have hsub : ENNReal.ofReal t - ENNReal.ofReal ((p - 1) / p * t) = ENNReal.ofReal (t / p) := by
    rw [← ENNReal.ofReal_sub _ hst]
    congr 1
    field_simp
    ring
  simpa only [hsub] using h (ENNReal.ofReal t) (ENNReal.ofReal ((p - 1) / p * t))

/-- Splitting `t ^ p` as `p t ^ (p - 1)` times `t / p`, to integrate the estimate at height `t`. -/
private theorem ofReal_rpow_eq_ofReal_mul_mul_ofReal_div (hp0 : 0 < p) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p = ENNReal.ofReal (p * t ^ (p - 1)) * ENNReal.ofReal (t / p) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ht.le hp0.le, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_sub_one ht.ne']
  congr 1
  field_simp

/-- Cancelling the powers of `t` between the weight `p t ^ (p - 1)` of the height `t` and a bound
carrying the factor `t ^ (1 - p)`. -/
private theorem ofReal_mul_rpow_sub_one_mul_ofReal_rpow_one_sub_mul (hp0 : 0 < p) {t : ℝ}
    (ht : 0 < t) (a : ℝ) :
    ENNReal.ofReal (p * t ^ (p - 1)) * ENNReal.ofReal (t ^ (1 - p) * a) =
      ENNReal.ofReal (p * a) := by
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_assoc (t ^ (p - 1)),
    ← Real.rpow_add ht, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero, one_mul]

/-- The beta coefficient of the first moment of a truncation: `Γ(2) Γ(p - 1) / Γ(p) = 1 / (p - 1)`
for `1 < p`. -/
private theorem gamma_one_add_one_mul_gamma_sub_one_div_gamma (hp : 1 < p) :
    Real.Gamma (1 + 1) * Real.Gamma (p - 1) / Real.Gamma p = (p - 1)⁻¹ := by
  have hΓ : Real.Gamma p = (p - 1) * Real.Gamma (p - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one (sub_ne_zero.2 hp.ne')
  rw [one_add_one_eq_two, Real.Gamma_two, one_mul, hΓ]
  field_simp [(Real.Gamma_pos_of_pos (sub_pos.2 hp)).ne']

/-- The real constant of the strong and weak bounds: `p' (1 - 1 / p) ^ (1 - p) = p' ^ p` for
`p' = p / (p - 1)`. -/
private theorem div_mul_rpow_one_sub_eq (hp : 1 < p) :
    p / (p - 1) * ((p - 1) / p) ^ (1 - p) = (p / (p - 1)) ^ p := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg (div_pos (by linarith) (by linarith)).le,
    ← Real.inv_rpow (div_pos (by linarith) (by linarith)).le, inv_div,
    Real.rpow_sub_one hq.ne']
  field_simp

/-- Truncation below `(1 - 1 / p) t` costs at most `t ^ (1 - p) / p` times the `p`-th power,
for `1 ≤ p`. This is Bernoulli's inequality `1 + p (z - 1) ≤ z ^ p` at `z = y / t`. -/
private theorem tsub_ofReal_le_ofReal_mul_rpow (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) (y : ℝ≥0∞) :
    y - ENNReal.ofReal ((p - 1) / p * t) ≤ ENNReal.ofReal (t ^ (1 - p) / p) * y ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction y using ENNReal.recTopCoe with
  | top =>
    rw [ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (div_pos (Real.rpow_pos_of_pos ht _) hp0)).ne'
  | coe y =>
    set z : ℝ := (y : ℝ) / t
    have hz : 0 ≤ z := div_nonneg (NNReal.coe_nonneg y) ht.le
    have hbern := one_add_mul_self_le_rpow_one_add (s := z - 1) (by linarith) hp
    rw [show 1 + (z - 1) = z by ring] at hbern
    have hy : (y : ℝ) = t * z := by simp only [z]; field_simp
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg y) hp0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : t ^ (1 - p) / p * (y : ℝ) ^ p = t / p * z ^ p := by
      rw [hy, Real.mul_rpow ht.le hz, div_mul_eq_mul_div, ← mul_assoc, ← Real.rpow_add ht,
        show 1 - p + p = 1 by ring, Real.rpow_one]
      ring
    rw [hpow, hy]
    calc t * z - (p - 1) / p * t = t / p * (1 + p * (z - 1)) := by field_simp; ring
      _ ≤ t / p * z ^ p := by gcongr

/-- **Weak-type bound from a shifted superlevel estimate.** If
`(t - c) * ν₁ {t < U} ≤ ∫⁻ (g - c) ∂ν₂` for all `t` and `c`, then the weak `Lᵖ` norm of `U` for
`ν₁` is at most the `Lᵖ` norm of `g` for `ν₂`, for every `1 ≤ p < ∞`. -/
theorem eLorentzNorm_top_le_eLpNorm_of_forall_tsub_mul_measure_lt_le (hp : 1 ≤ p)
    (hU : AEMeasurable U ν₁)
    (h : ∀ t c : ℝ≥0∞, (t - c) * ν₁ {x | t < U x} ≤ ∫⁻ x, (g x - c) ∂ν₂) :
    eLorentzNorm U (ENNReal.ofReal p) ∞ ν₁ ≤ eLpNorm g (ENNReal.ofReal p) ν₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow : eLorentzNorm U (ENNReal.ofReal p) ∞ ν₁ ^ p ≤ ∫⁻ x, g x ^ p ∂ν₂ := by
    refine eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le hp0 hU.aestronglyMeasurable
      fun t ht ↦ ?_
    simp only [eNorm_eq_self]
    have hint : ∫⁻ x, (g x - ENNReal.ofReal ((p - 1) / p * t)) ∂ν₂ ≤
        ENNReal.ofReal (t ^ (1 - p) / p) * ∫⁻ x, g x ^ p ∂ν₂ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun x ↦ tsub_ofReal_le_ofReal_mul_rpow hp ht (g x)
    calc ENNReal.ofReal t ^ p * ν₁ {x | ENNReal.ofReal t < U x}
        = ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal (t / p) * ν₁ {x | ENNReal.ofReal t < U x}) := by
          rw [ofReal_rpow_eq_ofReal_mul_mul_ofReal_div hp0 ht, mul_assoc]
      _ ≤ ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal (t ^ (1 - p) / p) * ∫⁻ x, g x ^ p ∂ν₂) :=
          mul_le_mul_right ((ofReal_div_mul_measure_lt_le hp h ht).trans hint) _
      _ = ∫⁻ x, g x ^ p ∂ν₂ := by
          rw [← mul_assoc, div_eq_mul_inv,
            ofReal_mul_rpow_sub_one_mul_ofReal_rpow_one_sub_mul hp0 ht, mul_inv_cancel₀ hp0.ne',
            ENNReal.ofReal_one, one_mul]
  by_cases hg : AEStronglyMeasurable g ν₂
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hg]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one]
  exact hpow

/-- **Strong `Lᵖ` bound from a shifted superlevel estimate**, in lower-integral form. If
`(t - c) * ν₁ {t < U} ≤ ∫⁻ (g - c) ∂ν₂` for all `t` and `c`, then for `1 < p`
`∫⁻ U ^ p ∂ν₁ ≤ (p / (p - 1)) ^ p * ∫⁻ g ^ p ∂ν₂`. -/
theorem lintegral_rpow_le_of_forall_tsub_mul_measure_lt_le (hp : 1 < p)
    (hU : AEMeasurable U ν₁) (hg : AEMeasurable g ν₂)
    (h : ∀ t c : ℝ≥0∞, (t - c) * ν₁ {x | t < U x} ≤ ∫⁻ x, (g x - c) ∂ν₂) :
    ∫⁻ x, U x ^ p ∂ν₁ ≤ ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, g x ^ p ∂ν₂ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set s : ℝ := (p - 1) / p
  have hs : 0 < s := div_pos (by linarith) hp0
  -- The first moments of the truncations `g - s t`, integrated in the height `t`.
  have hmom := ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul hg zero_lt_one hp hs
  simp only [ENNReal.rpow_one, gamma_one_add_one_mul_gamma_sub_one_div_gamma hp] at hmom
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν₁ hU hp0]
  calc ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), ν₁ {x | ENNReal.ofReal t < U x} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal p *
          ((∫⁻ x, (g x - ENNReal.ofReal (s * t)) ∂ν₂) * ENNReal.ofReal (t ^ (p - 1 - 1))) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_) _
        have hsplit : ENNReal.ofReal (t ^ (p - 1)) =
            ENNReal.ofReal (t / p) * (ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - 1 - 1))) := by
          rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (by positivity),
            Real.rpow_sub_one ht.ne' (p - 1)]
          congr 1
          field_simp
        rw [hsplit]
        calc ν₁ {x | ENNReal.ofReal t < U x} *
              (ENNReal.ofReal (t / p) * (ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - 1 - 1))))
            = (ENNReal.ofReal (t / p) * ν₁ {x | ENNReal.ofReal t < U x}) *
                (ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - 1 - 1))) := by ring
          _ ≤ (∫⁻ x, (g x - ENNReal.ofReal (s * t)) ∂ν₂) *
                (ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - 1 - 1))) := by
            gcongr
            exact ofReal_div_mul_measure_lt_le hp.le h ht
          _ = ENNReal.ofReal p * ((∫⁻ x, (g x - ENNReal.ofReal (s * t)) ∂ν₂) *
                ENNReal.ofReal (t ^ (p - 1 - 1))) := by ring
    _ = ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, g x ^ p ∂ν₂ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmom, ← mul_assoc,
          ← ENNReal.ofReal_mul hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (div_pos hp0 (by linarith)).le hp0.le,
          ← div_mul_rpow_one_sub_eq hp]
        congr 2
        ring

/-- **Strong `Lᵖ` bound from a shifted superlevel estimate.** If
`(t - c) * ν₁ {t < U} ≤ ∫⁻ (g - c) ∂ν₂` for all `t` and `c`, then for `1 < p < ∞`, the `Lᵖ`
norm of `U` for `ν₁` is at most `p / (p - 1)` times the `Lᵖ` norm of `g` for `ν₂`. -/
theorem eLpNorm_le_of_forall_tsub_mul_measure_lt_le (hp : 1 < p) (hU : AEMeasurable U ν₁)
    (h : ∀ t c : ℝ≥0∞, (t - c) * ν₁ {x | t < U x} ≤ ∫⁻ x, (g x - c) ∂ν₂) :
    eLpNorm U (ENNReal.ofReal p) ν₁ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm g (ENNReal.ofReal p) ν₂ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hg : AEStronglyMeasurable g ν₂
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (div_pos hp0 (by linarith))).ne'
  have hne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hU.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, U x ^ p ∂ν₁) ^ (1 / p)
      ≤ (ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, g x ^ p ∂ν₂) ^ (1 / p) := by
        gcongr
        exact lintegral_rpow_le_of_forall_tsub_mul_measure_lt_le hp hU hg.aemeasurable h
    _ = ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, g x ^ p ∂ν₂) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Weak `Lᵖ` to weak `Lᵖ` bound from a shifted superlevel estimate.** If
`(t - c) * ν₁ {t < U} ≤ ∫⁻ (g - c) ∂ν₂` for all `t` and `c`, then for `1 < p < ∞` the weak `Lᵖ`
norm of `U` for `ν₁` is at most `p / (p - 1)` times the weak `Lᵖ` norm of `g` for `ν₂`. -/
theorem eLorentzNorm_top_le_of_forall_tsub_mul_measure_lt_le (hp : 1 < p)
    (hU : AEMeasurable U ν₁)
    (h : ∀ t c : ℝ≥0∞, (t - c) * ν₁ {x | t < U x} ≤ ∫⁻ x, (g x - c) ∂ν₂) :
    eLorentzNorm U (ENNReal.ofReal p) ∞ ν₁ ≤
      ENNReal.ofReal (p / (p - 1)) * eLorentzNorm g (ENNReal.ofReal p) ∞ ν₂ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hg : AEStronglyMeasurable g ν₂
  swap
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hg, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (div_pos hp0 (by linarith))).ne'
  set K := eLorentzNorm g (ENNReal.ofReal p) ∞ ν₂
  have hpow : eLorentzNorm U (ENNReal.ofReal p) ∞ ν₁ ^ p ≤
      (ENNReal.ofReal (p / (p - 1)) * K) ^ p := by
    refine eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le hp0 hU.aestronglyMeasurable
      fun t ht ↦ ?_
    simp only [eNorm_eq_self]
    have hs : 0 < (p - 1) / p := div_pos (by linarith) hp0
    -- The first moment of the truncation `g - (1 - 1 / p) t`, from the weak `Lᵖ` bound on `g`.
    have htail : ∫⁻ x, (g x - ENNReal.ofReal ((p - 1) / p * t)) ∂ν₂ ≤
        ENNReal.ofReal (t ^ (1 - p) * ((p - 1)⁻¹ * ((p - 1) / p) ^ (1 - p))) * K ^ p := by
      have h := lintegral_tsub_rpow_le_of_measure_lt_le zero_lt_one hp (mul_pos hs ht) (W := K ^ p)
        fun r hr ↦ by
          simpa only [eNorm_eq_self] using measure_ofReal_lt_enorm_le_rpow_neg_mul_eLorentzNorm_top
            hp0 ((mul_pos hs ht).trans hr) (f := g) (μ := ν₂)
      simp only [ENNReal.rpow_one, gamma_one_add_one_mul_gamma_sub_one_div_gamma hp,
        Real.mul_rpow hs.le ht.le] at h
      exact h.trans_eq (by congr 2; ring)
    calc ENNReal.ofReal t ^ p * ν₁ {x | ENNReal.ofReal t < U x}
        = ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal (t / p) * ν₁ {x | ENNReal.ofReal t < U x}) := by
          rw [ofReal_rpow_eq_ofReal_mul_mul_ofReal_div hp0 ht, mul_assoc]
      _ ≤ ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal (t ^ (1 - p) * ((p - 1)⁻¹ * ((p - 1) / p) ^ (1 - p))) * K ^ p) :=
          mul_le_mul_right ((ofReal_div_mul_measure_lt_le hp.le h ht).trans htail) _
      _ = (ENNReal.ofReal (p / (p - 1)) * K) ^ p := by
          rw [← mul_assoc, ofReal_mul_rpow_sub_one_mul_ofReal_rpow_one_sub_mul hp0 ht,
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (div_pos hp0 (by linarith)).le hp0.le,
            ← div_mul_rpow_one_sub_eq hp]
          congr 2
          ring
  exact (ENNReal.rpow_le_rpow_iff hp0).1 hpow

/-- **`L∞` bound from a shifted superlevel estimate.** If
`(t - c) * ν₁ {t < U} ≤ ∫⁻ (g - c) ∂ν₂` for all `t` and `c`, then the essential bound of `U` for
`ν₁` is at most the essential bound of `g` for `ν₂`. -/
theorem eLpNorm_top_le_of_forall_tsub_mul_measure_lt_le (hU : AEMeasurable U ν₁)
    (h : ∀ t c : ℝ≥0∞, (t - c) * ν₁ {x | t < U x} ≤ ∫⁻ x, (g x - c) ∂ν₂) :
    eLpNorm U ∞ ν₁ ≤ eLpNorm g ∞ ν₂ := by
  by_cases hg : AEStronglyMeasurable g ν₂
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hg]
  rw [eLpNorm_exponent_top hU.aestronglyMeasurable, eLpNorm_exponent_top hg]
  set K := eLpNormEssSup g ν₂
  rcases eq_or_ne K ∞ with hK | hK
  · rw [hK]
    exact le_top
  -- Above the essential bound of `g` the right-hand side vanishes.
  have hgK : ∫⁻ x, (g x - K) ∂ν₂ = 0 := by
    have hgc : AEMeasurable (fun x ↦ g x - K) ν₂ := hg.aemeasurable.sub aemeasurable_const
    rw [lintegral_eq_zero_iff' hgc]
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := ν₂)] with x hx
    rw [eNorm_eq_self] at hx
    exact tsub_eq_zero_of_le hx
  have hnull (n : ℕ) : ν₁ {x | K + (n : ℝ≥0∞)⁻¹ < U x} = 0 := by
    have hpos : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
    have hn := h (K + (n : ℝ≥0∞)⁻¹) K
    rw [hgK, ENNReal.add_sub_cancel_left hK, nonpos_iff_eq_zero, mul_eq_zero] at hn
    exact hn.resolve_left hpos
  have hsub : {x | ¬ U x ≤ K} ⊆ ⋃ n : ℕ, {x | K + (n : ℝ≥0∞)⁻¹ < U x} := fun x hx ↦ by
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt (not_le.1 hx)).ne'
    exact mem_iUnion.2 ⟨n, lt_tsub_iff_left.1 hn⟩
  have hae : ∀ᵐ x ∂ν₁, U x ≤ K :=
    ae_iff.2 (measure_mono_null hsub (measure_iUnion_null hnull))
  exact essSup_le_of_ae_le K (hae.mono fun x hx ↦ by simpa only [eNorm_eq_self] using hx)

end TauCeti
