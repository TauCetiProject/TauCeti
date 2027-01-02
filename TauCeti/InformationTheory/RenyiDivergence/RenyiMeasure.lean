/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# The Rényi measure: the normalized geometric mean of two measures

For two measures `μ` and `ν` with densities `p` and `q` relative to `μ + ν`, the *Rényi measure* of
order `a` is the measure with density `p^a q^(1-a) exp (renyiMeasureExponent a μ ν)`. For
probability measures and an order `a > 0` at which the Rényi divergence `D_a(μ ‖ ν)` is finite, the
exponent is `(1 - a) D_a(μ ‖ ν)` and the exponential is the inverse of the Hellinger integral
`∫ p^a q^(1-a)`. So the Rényi measure is then the probability measure proportional to the geometric
mean `p^a q^(1-a)`. It is also called the tilting of `μ` towards `ν`. The definition makes sense for
all measures, but the results below on densities, absolute continuity, scaling and the orders `0`
and `1` are for σ-finite measures.

For general measures, the exponent `TauCeti.renyiMeasureExponent a μ ν` is the real number
`(1 - a) (D_a(μ ‖ ν)).toReal`, in which an infinite divergence is replaced by `0`. For `a ≠ 0` the
divergence `D_a(μ ‖ ν)` is that of the normalizations of `μ` and `ν`. At the order `0` the exponent
is `-log ν' {dμ/dν > 0}`, with `ν'` the normalization of `ν` and an infinite logarithm replaced by
`0`.

The exponent does not change when the measures are multiplied by constants in `(0, ∞)`. Hence, for
σ-finite measures, multiplying `μ` by `c` and `ν` by `d` multiplies the Rényi measure by
`c^a d^(1-a)` (`TauCeti.renyiMeasure_smul_smul`).

For probability measures `μ` and `ν` that are not mutually singular and `0 < a < 1`, the Rényi
measure is the unique law that minimizes the weighted sum `a KL(ξ ‖ μ) + (1 - a) KL(ξ ‖ ν)` of
relative entropies over all laws `ξ`; see `TauCeti.mul_renyiDiv_eq_iInf_klDiv` and
`TauCeti.mul_klDiv_add_mul_klDiv_eq_mul_renyiDiv_iff`.

## Main definitions

* `TauCeti.renyiMeasureExponent a μ ν`: the exponent of the normalizing constant.
* `TauCeti.renyiMeasure a μ ν`: the Rényi measure of order `a`.

## Main results

* `TauCeti.renyiMeasureExponent_eq_mul_toReal_renyiDiv`, `TauCeti.renyiMeasureExponent_zero`: the
  exponent through `TauCeti.renyiDiv` at every order, and through `ν' {dμ/dν > 0}` at the order
  `0`, with infinite values replaced by `0`.
* `TauCeti.renyiMeasureExponent_self`: the exponent of a measure and itself is `0`.
* `TauCeti.renyiMeasure_eq_withDensity`: for σ-finite `μ` and `ν`, the density may be computed
  relative to any σ-finite measure dominating both.
* `TauCeti.renyiMeasure_eq_withDensity_right`, `TauCeti.renyiMeasure_eq_withDensity_left`: the
  densities `(dμ/dν)^a exp (renyiMeasureExponent a μ ν)` relative to `ν`, for `a < 1` or `μ ≪ ν`,
  and `(dν/dμ)^(1-a) exp (renyiMeasureExponent a μ ν)` relative to `μ`, for `a > 0` or `ν ≪ μ`, for
  σ-finite `μ` and `ν`.
* `TauCeti.renyiMeasure_smul_smul`: scaling σ-finite `μ` by `c` and `ν` by `d`, with
  `c, d ∈ (0, ∞)`, scales it by `c^a d^(1-a)`.
* `TauCeti.isProbabilityMeasure_renyiMeasure`: for probability measures, `a > 0` and
  `D_a(μ ‖ ν) ≠ ∞`, it is a probability measure.
* `TauCeti.renyiMeasure_eq_inv_hellingerIntegral_smul_withDensity`: under the same hypotheses, it
  is `(H_a(μ, ν))⁻¹ • ν.withDensity ((dμ/dν)^a)`, with `H_a` the Hellinger integral.
* `TauCeti.renyiMeasure_absolutelyContinuous_left`,
  `TauCeti.renyiMeasure_absolutelyContinuous_right`: for σ-finite `μ` and `ν`, it is absolutely
  continuous with respect to `μ` if `a > 0` and with respect to `ν` if `a < 1`.
* `TauCeti.absolutelyContinuous_renyiMeasure`: for σ-finite `μ` and `ν`, a measure absolutely
  continuous with respect to both is absolutely continuous with respect to it.
* `TauCeti.renyiMeasure_one`: the Rényi measure of order `1` of σ-finite measures is `μ`.
* `TauCeti.renyiMeasure_one_sub`: for `0 < a < 1`, exchanging the measures replaces the order `a` by
  `1 - a`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 30; Theorem 4 for the order `0`.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2024: equation (7.78), where it is the tilting of `μ` towards `ν`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/Renyi/Variational.lean` by Rémy Degenne and Lorenzo Luccioli, sections
`RenyiMeasure`, `RnDeriv` and `WithDensity`. The definition of `renyiMeasure` there is adapted from
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ ν ξ ζ : Measure X} {a : ℝ}

/-- The exponent in the normalizing constant of the Rényi measure: `(1 - a) D_a(μ ‖ ν)`, with an
infinite divergence replaced by `0`. -/
noncomputable def renyiMeasureExponent (a : ℝ) (μ ν : Measure X) : ℝ :=
  (1 - a) * (renyiDiv a μ ν).toReal

/-- The exponent is `(1 - a) D_a(μ ‖ ν)`, with an infinite divergence replaced by `0`, for arbitrary
measures and every order. -/
theorem renyiMeasureExponent_eq_mul_toReal_renyiDiv (a : ℝ) (μ ν : Measure X) :
    renyiMeasureExponent a μ ν = (1 - a) * (renyiDiv a μ ν).toReal :=
  (rfl)

/-- At the order `0`, the exponent is `-log ν' {dμ/dν > 0}`, with `ν'` the normalization of `ν`, and
with an infinite logarithm, which occurs if `ν' {dμ/dν > 0} = 0`, replaced by `0`. -/
theorem renyiMeasureExponent_zero (μ ν : Measure X) :
    renyiMeasureExponent 0 μ ν =
      (-ENNReal.log (((ν univ)⁻¹ • ν) {x | 0 < μ.rnDeriv ν x})).toENNReal.toReal := by
  rw [renyiMeasureExponent_eq_mul_toReal_renyiDiv, Measure.renyiDiv_zero_def, sub_zero, one_mul]

/-- At the order `1`, the exponent is `0`. -/
@[simp]
theorem renyiMeasureExponent_one (μ ν : Measure X) : renyiMeasureExponent 1 μ ν = 0 := by
  simp [renyiMeasureExponent_eq_mul_toReal_renyiDiv]

/-- At the order `0`, the exponent is `0` if `ν ≪ μ`, for σ-finite measures. -/
theorem renyiMeasureExponent_zero_of_absolutelyContinuous [SigmaFinite μ] [SigmaFinite ν]
    (h : ν ≪ μ) : renyiMeasureExponent 0 μ ν = 0 := by
  have hs : ((ν univ)⁻¹ • ν) {x | 0 < μ.rnDeriv ν x} = ((ν univ)⁻¹ • ν) univ :=
    measure_congr (Filter.eventuallyEqSet_univ.mpr
      (Measure.smul_absolutelyContinuous.ae_le (Measure.rnDeriv_pos' h)))
  rw [renyiMeasureExponent_zero, hs]
  rcases eq_zero_or_isProbabilityMeasure ((ν univ)⁻¹ • ν) with h | h
  · simp [h]
  · rw [measure_univ, ENNReal.log_one, neg_zero, EReal.toENNReal_zero, ENNReal.toReal_zero]

/-- The exponent of a measure and itself is `0`, for every order. -/
@[simp]
theorem renyiMeasureExponent_self (a : ℝ) (μ : Measure X) :
    renyiMeasureExponent a μ μ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · by_cases hμ : μ univ = ∞
    · rw [renyiMeasureExponent_eq_mul_toReal_renyiDiv,
        Measure.renyiDiv_zero_eq_top_of_measure_univ_eq_top μ hμ, ENNReal.toReal_top, mul_zero]
    have : IsFiniteMeasure μ := ⟨Ne.lt_top hμ⟩
    exact renyiMeasureExponent_zero_of_absolutelyContinuous .rfl
  rw [renyiMeasureExponent_eq_mul_toReal_renyiDiv,
    ← renyiDiv_inv_measure_univ_smul_of_ne_zero ha, mul_eq_zero]
  right
  rcases eq_zero_or_isProbabilityMeasure ((μ univ)⁻¹ • μ) with h | h
  · rcases eq_or_ne a 1 with rfl | ha₁
    · rw [h, Measure.renyiDiv_one_def]
      simp
    · rw [h, renyiDiv_zero_measure_left ha₁, ENNReal.toReal_top]
  · rw [renyiDiv_self, ENNReal.toReal_zero]

/-- For `0 < a < 1`, exchanging the measures replaces the order `a` of the exponent by `1 - a`. -/
theorem renyiMeasureExponent_one_sub (ha₀ : 0 < a) (ha₁ : a < 1) (μ ν : Measure X) :
    renyiMeasureExponent (1 - a) ν μ = renyiMeasureExponent a μ ν := by
  have h := congrArg ENNReal.toReal
    (ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub (P := μ) (Q := ν) ha₀ ha₁)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ha₁.le),
    ENNReal.toReal_ofReal ha₀.le] at h
  rw [renyiMeasureExponent_eq_mul_toReal_renyiDiv, renyiMeasureExponent_eq_mul_toReal_renyiDiv,
    sub_sub_cancel, h]

/-- The exponent does not change when the measures `μ` and `ν` are multiplied by constants in
`(0, ∞)`. -/
@[simp]
theorem renyiMeasureExponent_smul_smul (a : ℝ) (μ ν : Measure X) {c d : ℝ≥0∞} (hc₀ : c ≠ 0)
    (hc : c ≠ ∞) (hd₀ : d ≠ 0) (hd : d ≠ ∞) :
    renyiMeasureExponent a (c • μ) (d • ν) = renyiMeasureExponent a μ ν := by
  rw [renyiMeasureExponent_eq_mul_toReal_renyiDiv, renyiMeasureExponent_eq_mul_toReal_renyiDiv,
    renyiDiv_smul_smul a μ ν hc₀ hc hd₀ hd]

/-- The Rényi measure of order `a` of `μ` and `ν`: the measure with density
`p^a q^(1-a) exp (renyiMeasureExponent a μ ν)` relative to `μ + ν`, where `p` and `q` are the
densities of `μ` and `ν` relative to `μ + ν`. For probability measures, `a > 0` and
`D_a(μ ‖ ν) ≠ ∞`, the exponent is `(1 - a) D_a(μ ‖ ν)` and this is the normalized geometric mean of
`μ` and `ν` (`isProbabilityMeasure_renyiMeasure`). For probability measures, `a > 0` and
`D_a(μ ‖ ν) = ∞`, the exponential is `1` by convention. -/
noncomputable def renyiMeasure (a : ℝ) (μ ν : Measure X) : Measure X :=
  (μ + ν).withDensity fun x ↦ μ.rnDeriv (μ + ν) x ^ a * ν.rnDeriv (μ + ν) x ^ (1 - a) *
    ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν))

/-- The defining formula of the Rényi measure, with densities relative to `μ + ν`. -/
theorem renyiMeasure_def (a : ℝ) (μ ν : Measure X) :
    renyiMeasure a μ ν =
      (μ + ν).withDensity fun x ↦ μ.rnDeriv (μ + ν) x ^ a * ν.rnDeriv (μ + ν) x ^ (1 - a) *
        ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν)) :=
  (rfl)

/-- The Rényi measure of s-finite measures is s-finite, for every order. -/
instance [SFinite μ] [SFinite ν] (a : ℝ) : SFinite (renyiMeasure a μ ν) := by
  rw [renyiMeasure_def]
  infer_instance

/-- The total mass of the Rényi measure is the Hellinger integral multiplied by
`exp (renyiMeasureExponent a μ ν)`. -/
theorem renyiMeasure_univ (a : ℝ) (μ ν : Measure X) :
    renyiMeasure a μ ν univ = hellingerIntegral a μ ν *
      ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν)) := by
  rw [renyiMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_mul_const _ (by fun_prop), hellingerIntegral_def]

section SigmaFinite

variable [SigmaFinite μ] [SigmaFinite ν]

/-- The density of the Rényi measure of σ-finite measures `μ` and `ν` relative to any σ-finite
measure `ζ` that dominates both is `(dμ/dζ)^a (dν/dζ)^(1-a) exp (renyiMeasureExponent a μ ν)`. -/
theorem renyiMeasure_eq_withDensity [SigmaFinite ζ] (hμ : μ ≪ ζ) (hν : ν ≪ ζ) (a : ℝ) :
    renyiMeasure a μ ν = ζ.withDensity fun x ↦ μ.rnDeriv ζ x ^ a * ν.rnDeriv ζ x ^ (1 - a) *
      ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν)) := by
  ext s hs
  rw [renyiMeasure_def, withDensity_apply _ hs, withDensity_apply _ hs,
    ← setLIntegral_rnDeriv_mul (hμ.add_left hν) (by fun_prop) hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [μ.rnDeriv_rpow_mul_rnDeriv_rpow_ae_eq_rnDeriv_add_mul ν ζ a] with x hx
  rw [hx]
  ring

/-- If `a < 1`, or if `μ ≪ ν`, the density relative to `ν` of the Rényi measure of σ-finite measures
`μ` and `ν` is `(dμ/dν)^a exp (renyiMeasureExponent a μ ν)`. -/
theorem renyiMeasure_eq_withDensity_right (h : a < 1 ∨ μ ≪ ν) :
    renyiMeasure a μ ν = ν.withDensity fun x ↦
      μ.rnDeriv ν x ^ a * ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν)) := by
  ext s hs
  rw [renyiMeasure_def, withDensity_apply _ hs, withDensity_apply _ hs,
    ← setLIntegral_rnDeriv_mul (Measure.absolutelyContinuous_add_self μ ν) (by fun_prop) hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Measure.rnDeriv_rpow_mul_rnDeriv_rpow_ae_eq_mul_rnDeriv_rpow h] with x hx
  rw [hx, mul_assoc]

/-- If `a > 0`, or if `ν ≪ μ`, the density relative to `μ` of the Rényi measure of σ-finite measures
`μ` and `ν` is `(dν/dμ)^(1-a) exp (renyiMeasureExponent a μ ν)`. -/
theorem renyiMeasure_eq_withDensity_left (h : 0 < a ∨ ν ≪ μ) :
    renyiMeasure a μ ν = μ.withDensity fun x ↦
      ν.rnDeriv μ x ^ (1 - a) * ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν)) := by
  ext s hs
  rw [renyiMeasure_def, withDensity_apply _ hs, withDensity_apply _ hs,
    ← setLIntegral_rnDeriv_mul (Measure.absolutelyContinuous_self_add μ ν) (by fun_prop) hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  have hx := Measure.rnDeriv_rpow_mul_rnDeriv_rpow_ae_eq_mul_rnDeriv_rpow (μ := ν) (ν := μ)
    (a := 1 - a) (h.imp_left (sub_lt_self 1))
  rw [add_comm ν μ, sub_sub_cancel] at hx
  filter_upwards [hx] with x hx
  rw [mul_comm (μ.rnDeriv _ _ ^ a), hx, mul_assoc]

/-- For σ-finite measures `μ` and `ν` with `a < 1` or `μ ≪ ν`, the Radon–Nikodym derivative of the
Rényi measure with respect to `ν` is `(dμ/dν)^a exp (renyiMeasureExponent a μ ν)`, `ν`-almost
everywhere. -/
theorem rnDeriv_renyiMeasure_right (h : a < 1 ∨ μ ≪ ν) :
    (renyiMeasure a μ ν).rnDeriv ν =ᵐ[ν] fun x ↦
      μ.rnDeriv ν x ^ a * ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν)) := by
  rw [renyiMeasure_eq_withDensity_right h]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

/-- For σ-finite measures `μ` and `ν` with `a > 0` or `ν ≪ μ`, the Radon–Nikodym derivative of the
Rényi measure with respect to `μ` is `(dν/dμ)^(1-a) exp (renyiMeasureExponent a μ ν)`, `μ`-almost
everywhere. -/
theorem rnDeriv_renyiMeasure_left (h : 0 < a ∨ ν ≪ μ) :
    (renyiMeasure a μ ν).rnDeriv μ =ᵐ[μ] fun x ↦
      ν.rnDeriv μ x ^ (1 - a) * ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν)) := by
  rw [renyiMeasure_eq_withDensity_left h]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

/-- For `a > 0`, the Rényi measure of σ-finite measures `μ` and `ν` is absolutely continuous with
respect to `μ`. -/
theorem renyiMeasure_absolutelyContinuous_left (ha : 0 < a) : renyiMeasure a μ ν ≪ μ := by
  rw [renyiMeasure_eq_withDensity_left (.inl ha)]
  exact withDensity_absolutelyContinuous _ _

/-- For `a < 1`, the Rényi measure of σ-finite measures `μ` and `ν` is absolutely continuous with
respect to `ν`. -/
theorem renyiMeasure_absolutelyContinuous_right (ha : a < 1) : renyiMeasure a μ ν ≪ ν := by
  rw [renyiMeasure_eq_withDensity_right (.inl ha)]
  exact withDensity_absolutelyContinuous _ _

/-- A measure that is absolutely continuous with respect to both σ-finite measures `μ` and `ν` is
absolutely continuous with respect to their Rényi measure, for every order. -/
theorem absolutelyContinuous_renyiMeasure (a : ℝ) (hξμ : ξ ≪ μ) (hξν : ξ ≪ ν) :
    ξ ≪ renyiMeasure a μ ν := by
  have hμ := Measure.absolutelyContinuous_self_add μ ν
  have hν := Measure.absolutelyContinuous_add_self μ ν
  intro s hs
  rw [renyiMeasure_def, withDensity_apply_eq_zero (by fun_prop)] at hs
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((hξμ.trans hμ) hs),
    hξμ.ae_le (Measure.rnDeriv_pos hμ), hξν.ae_le (Measure.rnDeriv_pos hν),
    (hξμ.trans hμ).ae_le (μ.rnDeriv_lt_top (μ + ν)),
    (hξμ.trans hμ).ae_le (ν.rnDeriv_lt_top (μ + ν))] with x hx hp hq hp' hq' hxs
  refine hx ⟨mul_ne_zero (mul_ne_zero (ENNReal.rpow_pos hp hp'.ne).ne'
    (ENNReal.rpow_pos hq hq'.ne).ne') ?_, hxs⟩
  exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)

/-- For `0 ≤ a ≤ 1`, the Rényi measure of σ-finite measures is σ-finite. -/
theorem sigmaFinite_renyiMeasure (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    SigmaFinite (renyiMeasure a μ ν) := by
  rw [renyiMeasure_def]
  refine SigmaFinite.withDensity_of_ne_top ?_
  filter_upwards [μ.rnDeriv_lt_top (μ + ν), ν.rnDeriv_lt_top (μ + ν)] with x hp hq
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha₀ hp.ne)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ha₁) hq.ne)) ENNReal.ofReal_ne_top

/-- Multiplying the σ-finite measures `μ` by `c` and `ν` by `d`, with `c, d ∈ (0, ∞)`, multiplies
their Rényi measure of order `a` by `c^a d^(1-a)`. -/
theorem renyiMeasure_smul_smul (a : ℝ) (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    {c d : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (hd₀ : d ≠ 0) (hd : d ≠ ∞) :
    renyiMeasure a (c • μ) (d • ν) = (c ^ a * d ^ (1 - a)) • renyiMeasure a μ ν := by
  have hexp := renyiMeasureExponent_smul_smul a μ ν hc₀ hc hd₀ hd
  have hμ := (Measure.absolutelyContinuous_self_add μ ν).smul_left c
  have hν := (Measure.absolutelyContinuous_add_self μ ν).smul_left d
  have : SigmaFinite (c • μ) := by
    lift c to ℝ≥0 using hc
    rw [← ENNReal.smul_def]
    infer_instance
  have : SigmaFinite (d • ν) := by
    lift d to ℝ≥0 using hd
    rw [← ENNReal.smul_def]
    infer_instance
  rw [renyiMeasure_eq_withDensity hμ hν, renyiMeasure_def,
    ← withDensity_smul _ (by fun_prop), hexp]
  refine withDensity_congr_ae ?_
  filter_upwards [μ.rnDeriv_rpow_mul_rnDeriv_rpow_smul_ae_eq ν (μ + ν) a hc hd] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Rényi measure of order `1` of σ-finite measures `μ` and `ν` is `μ`. -/
@[simp]
theorem renyiMeasure_one (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    renyiMeasure 1 μ ν = μ := by
  simp [renyiMeasure_eq_withDensity_left (μ := μ) (ν := ν) (.inl one_pos)]

end SigmaFinite

/-- The Rényi measure of a σ-finite measure with itself is that measure, for every order. -/
@[simp]
theorem renyiMeasure_self (a : ℝ) (μ : Measure X) [SigmaFinite μ] :
    renyiMeasure a μ μ = μ := by
  rw [renyiMeasure_eq_withDensity_right (.inr .rfl)]
  conv_rhs => rw [← withDensity_one (μ := μ)]
  refine withDensity_congr_ae ?_
  filter_upwards [μ.rnDeriv_self] with x hx
  simp [hx]

/-- For `0 < a < 1`, exchanging the two measures replaces the order `a` of the Rényi measure by
`1 - a`. -/
theorem renyiMeasure_one_sub (ha₀ : 0 < a) (ha₁ : a < 1) (μ ν : Measure X) :
    renyiMeasure (1 - a) ν μ = renyiMeasure a μ ν := by
  simp only [renyiMeasure_def, sub_sub_cancel, renyiMeasureExponent_one_sub ha₀ ha₁, add_comm ν μ]
  congr 1 with x
  ring

/-- For probability measures and an order `a > 0` with `D_a(μ ‖ ν) ≠ ∞`, the Rényi measure is a
probability measure. For `0 < a < 1` the divergence is finite exactly when `μ` and `ν` are not
mutually singular (`renyiDiv_eq_top_iff_mutuallySingular`). -/
theorem isProbabilityMeasure_renyiMeasure [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : 0 < a) (h : renyiDiv a μ ν ≠ ∞) : IsProbabilityMeasure (renyiMeasure a μ ν) := by
  refine ⟨?_⟩
  -- The exponents of the Hellinger integral and of the normalizing constant cancel.
  have hexp : (a - 1) * (renyiDiv a μ ν).toReal + (1 - a) * (renyiDiv a μ ν).toReal = 0 := by ring
  rw [renyiMeasure_univ, renyiMeasureExponent_eq_mul_toReal_renyiDiv,
    hellingerIntegral_eq_ofReal_exp ha h, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, hexp, Real.exp_zero, ENNReal.ofReal_one]

/-- For probability measures and an order `a > 0` with `D_a(μ ‖ ν) ≠ ∞`, the Rényi measure is the
geometric mean `ν.withDensity ((dμ/dν)^a)` divided by its mass, the Hellinger integral of order
`a`. -/
theorem renyiMeasure_eq_inv_hellingerIntegral_smul_withDensity [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ha₀ : 0 < a) (h : renyiDiv a μ ν ≠ ∞) :
    renyiMeasure a μ ν =
      (hellingerIntegral a μ ν)⁻¹ • ν.withDensity fun x ↦ μ.rnDeriv ν x ^ a := by
  -- At an order `a ≥ 1`, a finite divergence forces `μ ≪ ν`.
  have hac : a < 1 ∨ μ ≪ ν := (lt_or_ge a 1).imp_right fun ha ↦
    by_contra fun hac ↦ h (renyiDiv_eq_top_of_not_absolutelyContinuous ha hac)
  have hconst : ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν)) =
      (hellingerIntegral a μ ν)⁻¹ := by
    rw [hellingerIntegral_eq_ofReal_exp ha₀ h, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← Real.exp_neg, ← neg_mul, neg_sub, renyiMeasureExponent_eq_mul_toReal_renyiDiv]
  rw [renyiMeasure_eq_withDensity_right hac, hconst, ← withDensity_smul _ (by fun_prop)]
  congr 1 with x
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

end TauCeti
