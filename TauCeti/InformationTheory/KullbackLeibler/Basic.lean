/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Basic properties of Kullback–Leibler divergence

This file records general-purpose properties of log-likelihood ratios and Kullback–Leibler
divergence.

The quadratic bound for eventwise close measures is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Privacy/Basic.lean`.

## Main results

* `MeasureTheory.Measure.llr_eq_log_real_div_real_singleton`: on a singleton of
  nonzero finite reference mass, the log-likelihood ratio is the logarithm of the quotient of
  the two real singleton masses.
* `MeasureTheory.Measure.klDiv_map_measurableEquiv`: relative entropy between σ-finite measures
  is invariant under a measurable equivalence.
* `MeasureTheory.Measure.klDiv_withDensity_ofReal_ne_top`: for a σ-finite measure `μ` and an
  a.e. measurable density `h` with `h log h` integrable, `klDiv (μ.withDensity (ofReal ∘ h)) μ`
  is finite.
* `MeasureTheory.Measure.toReal_klDiv_withDensity_ofReal`: the relative entropy of the measure
  with an a.e. nonnegative integrable real density `h` with respect to a finite measure is the
  integral of `InformationTheory.klFun ∘ h`.
* `MeasureTheory.Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le`: finite
  measures with `|μ A - ν A| ≤ δ ν A` for all measurable `A` have `klDiv μ ν ≤ δ² ν univ`.
* `TauCeti.integrable_llr_of_ae_le`: for finite measures `μ ≪ ν`, the log-likelihood ratio
  `llr μ ν` is `μ`-integrable as soon as it is bounded above by a `μ`-integrable function.
* `TauCeti.ae_llr_le_log_of_le_smul`, `TauCeti.klDiv_ne_top_of_le_smul`: for `μ ≤ c • ν`, the
  log-likelihood ratio is at most `log c` `μ`-almost everywhere, and for finite measures the
  relative entropy `klDiv μ ν` is finite.
* `TauCeti.klDiv_inv_smul_ne_top`: for finite measures `μ ≪ ν` with `llr ν μ` integrable under
  `μ`, the relative entropy of `μ` from the scaled measure `(ν univ)⁻¹ • ν` is finite.
* `TauCeti.klDiv_le_ofReal_log_of_le_smul`: for probability measures with `μ ≤ c • ν`, the
  relative entropy `klDiv μ ν` is at most `log c`.
* `TauCeti.integral_klFun_comp`: under a finite measure, `∫ klFun ∘ h` is
  `∫ h log h + μ(univ) - ∫ h` when `h` is a.e. strongly measurable and `h log h` is integrable.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- On a singleton of nonzero finite reference mass, the log-likelihood ratio is the
logarithm of the quotient of the two real singleton masses. -/
theorem llr_eq_log_real_div_real_singleton (π R : Measure α) [π.HaveLebesgueDecomposition R]
    (x : α)
    (hR : R {x} ≠ 0) (hRtop : R {x} ≠ ∞) :
    llr π R x = Real.log (π.real {x} / R.real {x}) := by
  rw [llr, rnDeriv_eq_measure_singleton_div hR hRtop, ENNReal.toReal_div]
  rw [Measure.real, Measure.real]

/-- Relative entropy between σ-finite measures is invariant under a measurable equivalence:
the Radon–Nikodym derivative is transported along the equivalence. -/
theorem klDiv_map_measurableEquiv (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (e : α ≃ᵐ β) : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  by_cases hac : μ ≪ ν
  swap
  · refine (klDiv_of_not_ac hac).symm ▸ klDiv_of_not_ac fun h ↦ hac ?_
    simpa [Measure.map_map e.symm.measurable e.measurable] using h.map e.symm.measurable
  have hllr : (fun x ↦ llr (μ.map e) (ν.map e) (e x)) =ᵐ[μ] llr μ ν :=
    hac.ae_le <| by
      filter_upwards [e.measurableEmbedding.rnDeriv_map μ ν] with x hx
      simp [llr, hx]
  have hint : Integrable (llr (μ.map e) (ν.map e)) (μ.map e) ↔ Integrable (llr μ ν) μ := by
    rw [integrable_map_equiv]
    exact integrable_congr hllr
  by_cases hi : Integrable (llr μ ν) μ
  · rw [klDiv_of_ac_of_integrable (hac.map e.measurable) (hint.2 hi),
      klDiv_of_ac_of_integrable hac hi, integral_map_equiv, integral_congr_ae hllr]
    simp [measureReal_def, e.map_apply]
  · rw [klDiv_of_not_integrable hi, klDiv_of_not_integrable (mt hint.1 hi)]

/-- For a σ-finite measure `μ` and an a.e. measurable real density `h` with `h log h` integrable,
the relative entropy `klDiv (μ.withDensity (ENNReal.ofReal ∘ h)) μ` is finite. -/
theorem klDiv_withDensity_ofReal_ne_top {μ : Measure α} [SigmaFinite μ] {h : α → ℝ}
    (hm : AEMeasurable h μ) (hlog : Integrable (fun x ↦ h x * Real.log (h x)) μ) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ ≠ ∞ := by
  have hac := withDensity_absolutelyContinuous μ fun x ↦ ENNReal.ofReal (h x)
  refine InformationTheory.klDiv_ne_top hac ((integrable_rnDeriv_mul_log_iff hac).1 ?_)
  have hpos : Integrable (fun x ↦ max (h x) 0 * Real.log (max (h x) 0)) μ := by
    refine hlog.norm.mono'
      (Real.continuous_mul_log.comp_aestronglyMeasurable
        (hm.aestronglyMeasurable.sup aestronglyMeasurable_const))
      (.of_forall fun x ↦ ?_)
    rcases le_total (h x) 0 with hx | hx
    · simp only [max_eq_right hx, zero_mul, norm_zero, norm_nonneg]
    · simp [max_eq_left hx]
  refine hpos.congr ?_
  filter_upwards [rnDeriv_withDensity₀ μ hm.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal']

/-- The relative entropy of the measure with an a.e. nonnegative integrable real density `h` with
respect to a finite measure `μ` is `∫ (h log h + 1 - h) dμ`, the integral of
`InformationTheory.klFun ∘ h`. When this integral diverges, both sides are `0`. -/
theorem toReal_klDiv_withDensity_ofReal {μ : Measure α} [IsFiniteMeasure μ] {h : α → ℝ}
    (hh : 0 ≤ᵐ[μ] h) (hhi : Integrable h μ) :
    (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ).toReal = ∫ x, klFun (h x) ∂μ := by
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal hhi.2
  rw [toReal_klDiv_eq_integral_klFun (withDensity_absolutelyContinuous _ _)]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_withDensity₀ μ hhi.aemeasurable.ennreal_ofReal, hh] with x hx hx0
  rw [hx, ENNReal.toReal_ofReal hx0]

/-- If finite measures `μ` and `ν` satisfy `|μ A - ν A| ≤ δ ν A` for every measurable
set `A`, then `klDiv μ ν ≤ δ² ν univ`. In particular, the bound is `δ²` when `ν` is a
probability measure. -/
theorem klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ δ * ν.real A) :
    klDiv μ ν ≤ ENNReal.ofReal (δ ^ 2) * ν Set.univ := by
  have h' (A) (hA : MeasurableSet A) : |μ.real A - ν.real A| ≤ |δ| * ν.real A :=
    (h A hA).trans (mul_le_mul_of_nonneg_right (le_abs_self δ) measureReal_nonneg)
  have hle : μ ≤ ENNReal.ofReal (1 + |δ|) • ν := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (μ := μ),
      ← ofReal_measureReal (μ := ν), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h' A hA)).2])
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have hup := Measure.rnDeriv_le_of_le_smul hle
  have hlow : ∀ᵐ x ∂ν, ENNReal.ofReal (1 - |δ|) ≤ μ.rnDeriv ν x :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
      fun A hA _ ↦ by
        rw [Measure.setLIntegral_rnDeriv' hac hA, setLIntegral_const,
          ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
          ← ENNReal.ofReal_mul' measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h' A hA)).1])
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  refine (lintegral_mono_ae ?_).trans_eq (lintegral_const _)
  filter_upwards [hup, hlow] with x hx1 hx2
  refine ENNReal.ofReal_le_ofReal ?_
  have hne : μ.rnDeriv ν x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx1
  have hu : (μ.rnDeriv ν x).toReal ≤ 1 + |δ| :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hx1
  have hl : 1 - |δ| ≤ (μ.rnDeriv ν x).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne).mp hx2
  refine (TauCeti.klFun_le_sq_sub_one ENNReal.toReal_nonneg).trans ?_
  nlinarith [sq_abs δ]

end MeasureTheory.Measure

namespace TauCeti

open Real

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ}

/-- For finite measures `μ ≪ ν`, an integrable upper bound on the log-likelihood ratio
`llr μ ν` makes it integrable. Its negative part needs no hypothesis: `log t ≥ 1 - t⁻¹` bounds it
below by `1 - dν/dμ`, which is `μ`-integrable since `ν` is finite. -/
theorem integrable_llr_of_ae_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, llr μ ν x ≤ g x) : Integrable (llr μ ν) μ := by
  refine integrable_of_le_of_le (measurable_llr μ ν).aestronglyMeasurable ?_ h
    ((integrable_const 1).sub (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ))) hg
  filter_upwards [Measure.inv_rnDeriv hμν, Measure.rnDeriv_pos hμν,
    hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hx hpos hlt
  rw [Pi.sub_apply, ← hx, Pi.inv_apply, ENNReal.toReal_inv]
  exact one_sub_inv_le_log_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)

/-- If `μ ≤ c • ν`, then `dμ/dν ≤ c`, so the log-likelihood ratio `llr μ ν` is at most `log c`
almost everywhere for `μ`. For `c = 0` the measure `μ` is zero and the claim is vacuous. -/
theorem ae_llr_le_log_of_le_smul [SigmaFinite ν] {c : ℝ≥0}
    (h : μ ≤ c • ν) : ∀ᵐ x ∂μ, llr μ ν x ≤ log c := by
  have : SigmaFinite μ := Measure.sigmaFinite_of_le (c • ν) h
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  have hrn : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≤ c := hac.ae_le <|
    Measure.rnDeriv_le_of_le_smul (c := (c : ℝ≥0∞)) (by rwa [ENNReal.smul_def] at h)
  filter_upwards [hrn, Measure.rnDeriv_pos hac] with x hx hpos
  rw [llr_def]
  exact log_le_log (ENNReal.toReal_pos hpos.ne' (hx.trans_lt ENNReal.coe_lt_top).ne)
    (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hx)

/-- **Finiteness of the relative entropy of a dominated law.** If the finite measure `μ` is at
most `c • ν` for a finite measure `ν`, then `klDiv μ ν` is finite. -/
theorem klDiv_ne_top_of_le_smul [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ≥0}
    (h : μ ≤ c • ν) : klDiv μ ν ≠ ∞ :=
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  klDiv_ne_top hac
    (integrable_llr_of_ae_le hac (integrable_const (log c)) (ae_llr_le_log_of_le_smul h))

/-- For finite measures `μ ≪ ν` with `llr ν μ` integrable under `μ`, the relative entropy of `μ`
from the scaled measure `(ν univ)⁻¹ • ν` is finite. When `μ ≠ 0`, this scaled measure is the
probability measure proportional to `ν`. -/
theorem klDiv_inv_smul_ne_top [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (h : Integrable (llr ν μ) μ) : klDiv μ ((ν Set.univ)⁻¹ • ν) ≠ ∞ :=
  klDiv_ne_top (hμν.smul_right (ENNReal.inv_ne_zero.2 (measure_ne_top ν _)))
    ((integrable_congr (llr_inv_smul_ae_eq hμν)).2 ((integrable_const _).sub h))

/-- **Relative entropy of a dominated law.** If the probability measure `μ` is at most `c • ν`
for a probability measure `ν`, then `dμ/dν ≤ c`, so `klDiv μ ν ≤ log c`. For instance each
component of a uniform mixture of `M` laws has divergence at most `log M` from the mixture. -/
theorem klDiv_le_ofReal_log_of_le_smul [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0} (h : μ ≤ c • ν) : klDiv μ ν ≤ ENNReal.ofReal (log c) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  have hllr := ae_llr_le_log_of_le_smul h
  have hint := integrable_llr_of_ae_le hac (integrable_const (log c)) hllr
  rw [klDiv_of_ac_of_integrable hac hint]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using integral_mono_ae hint (integrable_const (log c)) hllr

/-- **The integral of `klFun ∘ h`.** Under a finite measure `μ`, if `h` is a.e. strongly measurable
and `h log h` is integrable, then `∫ klFun (h x) dμ = ∫ h log h dμ + μ(univ) - ∫ h dμ`; `h` is
then integrable (`MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_mul_log`). -/
theorem integral_klFun_comp [IsFiniteMeasure μ] {h : α → ℝ} (hm : AEStronglyMeasurable h μ)
    (hlog : Integrable (fun x ↦ h x * log (h x)) μ) :
    ∫ x, klFun (h x) ∂μ = ∫ x, h x * log (h x) ∂μ + μ.real Set.univ - ∫ x, h x ∂μ := by
  have hh := hm.integrable_of_integrable_mul_log hlog
  simp only [klFun_apply]
  rw [integral_sub ?_ hh, integral_add hlog (integrable_const 1), integral_const, smul_eq_mul,
    mul_one]
  exact hlog.add (integrable_const 1)

end TauCeti
