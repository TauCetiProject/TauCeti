/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.Smul
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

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

## Main statements

* `TauCeti.klDiv_add_klDiv_le_ofReal_mul_tvDist`: the relative entropy bound.

## References

* I. Sason and S. Verdú, *f-divergence inequalities*, IEEE Trans. Inform. Theory 62 (2016),
  5973–6006, for reverse Pinsker inequalities under bounds on the log-likelihood ratio.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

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

end TauCeti
