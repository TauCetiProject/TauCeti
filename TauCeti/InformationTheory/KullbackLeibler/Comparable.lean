/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.Smul
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv

/-!
# Relative entropy of comparable measures

Two measures `μ` and `ν` are *comparable* when `exp a • ν ≤ μ ≤ exp b • ν` for real numbers `a` and
`b`; for σ-finite measures their log-likelihood ratio then takes values in `[a, b]`
(`TauCeti.ae_llr_mem_Icc_of_smul_le_of_le_smul`). If the two bounds are `exp (-t)` and `exp t`,
their total variation distance and their relative entropies with respect to each other are small
with `t`:

```text
tvDist μ ν ≤ tanh (t / 2) * (μ univ + ν univ),
klDiv μ ν + klDiv ν μ ≤ t * tvDist μ ν.
```

The first estimate is `MeasureTheory.tvDist_le_tanh_mul_of_smul_le_of_le_smul`. The second one,
proved here for finite measures, is a reverse Pinsker inequality. For probability measures
the two give `tvDist μ ν ≤ t` and `klDiv μ ν ≤ t ^ 2`.

If only the upper bound `μ ≤ c • ν` is known, the relative entropy of `μ` with respect to `ν` is
still controlled linearly by the total variation distance, `klDiv μ ν ≤ max 1 c * tvDist μ ν`. So
along laws `μₙ ≤ c • νₙ` with a common `c`, convergence in total variation implies convergence in
relative entropy.

## Main statements

* `TauCeti.klDiv_add_klDiv_le_ofReal_mul_tvDist`: the relative entropy bound.
* `TauCeti.klDiv_le_ofReal_max_mul_tvDist_of_le_smul`: the bound under one-sided domination.

## References

* I. Sason and S. Verdú, *f-divergence inequalities*, IEEE Trans. Inform. Theory 62 (2016),
  5973–6006, for reverse Pinsker inequalities under bounds on the log-likelihood ratio.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {t : ℝ}

/-- **A reverse Pinsker inequality.** If `exp (-t) • ν ≤ μ ≤ exp t • ν` for a finite measure `ν`,
then the relative entropies of `μ` and `ν` with respect to each other have sum at most
`t * tvDist μ ν`. -/
theorem klDiv_add_klDiv_le_ofReal_mul_tvDist [IsFiniteMeasure ν]
    (h₁ : ENNReal.ofReal (Real.exp (-t)) • ν ≤ μ) (h₂ : μ ≤ ENNReal.ofReal (Real.exp t) • ν) :
    klDiv μ ν + klDiv ν μ ≤ ENNReal.ofReal (t * tvDist μ ν) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ((Real.exp t).toNNReal • ν) <| by
    rwa [ENNReal.ofReal, Measure.coe_nnreal_smul] at h₂
  have hνμ : ν ≪ μ :=
    Measure.absolutelyContinuous_of_smul_le (ENNReal.ofReal_pos.2 (Real.exp_pos (-t))).ne' h₁
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul h₂
  have hν : ∀ᵐ x ∂ν, ‖llr μ ν x‖ ≤ t :=
    (ae_llr_mem_Icc_of_smul_le_of_le_smul h₁ h₂).mono fun x hx ↦ abs_le.2 hx
  have hμ := hμν.ae_le hν
  have hm (m : Measure α) : AEStronglyMeasurable (llr μ ν) m :=
    (stronglyMeasurable_llr μ ν).aestronglyMeasurable
  have hiμ : Integrable (llr μ ν) μ := .of_bound (hm μ) t hμ
  have hneg : llr ν μ =ᵐ[ν] -llr μ ν := (neg_llr hνμ).mono fun x hx ↦ neg_eq_iff_eq_neg.1 hx
  have hiν : Integrable (llr ν μ) ν :=
    (integrable_congr hneg).2 (Integrable.of_bound (hm ν) t hν).neg
  have hllr : ∫ x, llr ν μ x ∂ν = -∫ x, llr μ ν x ∂ν :=
    (integral_congr_ae hneg).trans (integral_neg _)
  rw [klDiv_of_ac_of_integrable hμν hiμ, klDiv_of_ac_of_integrable hνμ hiν, ← ENNReal.ofReal_add
    (integral_llr_add_sub_measure_univ_nonneg hμν hiμ)
    (integral_llr_add_sub_measure_univ_nonneg hνμ hiν)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := (le_abs_self _).trans (norm_integral_sub_integral_le_mul_tvDist (hm μ) (hm ν) hμ hν)
  linarith

/-- `klFun x ≤ max 1 c * |x - 1|` for `0 ≤ x ≤ c`: below `1` the logarithm is nonpositive, and above
`1` it is at most `x - 1`. -/
private theorem klFun_le_max_mul_abs_sub_one {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) :
    klFun x ≤ max 1 c * |x - 1| := by
  rcases le_total x 1 with h1 | h1
  · rw [abs_of_nonpos (by linarith), klFun_apply]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx h1), le_max_left 1 c]
  · rw [abs_of_nonneg (by linarith)]
    refine (klFun_le_sq_sub_one hx).trans ?_
    nlinarith [hxc.trans (le_max_right 1 c)]

/-- **A reverse Pinsker inequality under one-sided domination.** If the finite measure `μ` is at
most `c • ν` for a finite measure `ν`, then `klDiv μ ν ≤ max 1 c * tvDist μ ν`. -/
theorem klDiv_le_ofReal_max_mul_tvDist_of_le_smul [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ≥0} (h : μ ≤ c • ν) : klDiv μ ν ≤ ENNReal.ofReal (max 1 c * tvDist μ ν) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  have hle : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ c := by
    filter_upwards [Measure.rnDeriv_le_of_le_smul (c := (c : ℝ≥0∞)) h] with x hx
    exact ENNReal.toReal_le_coe_of_le_coe hx
  have hint : Integrable (fun x ↦ |(μ.rnDeriv ν x).toReal - 1|) ν :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).abs
  have htv : tvDist μ ν = ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
    rw [tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv hac .rfl]
    refine integral_congr_ae ?_
    filter_upwards [ν.rnDeriv_self] with x hx
    rw [hx, ENNReal.toReal_one]
  rw [klDiv_eq_lintegral_klFun_of_ac hac, htv, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (.of_forall fun x ↦ by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [hle] with x hx
  exact ENNReal.ofReal_le_ofReal (klFun_le_max_mul_abs_sub_one ENNReal.toReal_nonneg hx)

end TauCeti
