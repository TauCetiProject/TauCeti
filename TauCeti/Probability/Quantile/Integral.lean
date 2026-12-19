/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of the quantile function

For an integrable law `μ` on `ℝ`, the quantile function `Q = μ.quantile` is integrable on the
closed interval `[0, 1]` of levels, and the mean of the smaller of two independent draws from `μ`
is `2 ∫_0^1 ∫_(0,u] Q(v) dv du`: by inverse transform sampling the two draws are `Q s` and `Q t`
for independent uniform levels `s` and `t`, and the smaller one is `Q` at the smaller level.

## Main results

* `MeasureTheory.Measure.integrableOn_quantile_Icc`: the quantile function of an integrable law is
  integrable on `[0, 1]`.
* `MeasureTheory.Measure.integral_min_prod_self_eq`:
  `∫ min(x, y) d(μ ⊗ μ) = 2 ∫_0^1 ∫_(0,u] Q(v) dv du`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.Measure

/-- The quantile function of an integrable law is integrable on the closed interval `[0, 1]`. -/
theorem integrableOn_quantile_Icc (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable id μ) : IntegrableOn μ.quantile (Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioo).2 ((integrableOn_quantile_iff μ).2 hμ)

/-- The mean of the smaller of two independent draws from an integrable law `μ`, through its
quantile function `Q`: `∫ min(x, y) d(μ ⊗ μ) = 2 ∫_0^1 ∫_(0,u] Q(v) dv du`. -/
theorem integral_min_prod_self_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    ∫ z, min z.1 z.2 ∂(μ.prod μ) =
      2 * ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioc 0 u, μ.quantile v := by
  set U : Measure ℝ := volume.restrict (Ioo 0 1) with hUdef
  set Q := μ.quantile
  have hmp := (measurePreserving_quantile μ).prod (measurePreserving_quantile μ)
  have hQ : Integrable Q U := (integrableOn_quantile_iff μ).2 hμ
  -- The smaller of `Q s` and `Q t` is `Q s` for `s ≤ t` and `Q t` for `t < s`.
  set F : ℝ × ℝ → ℝ := {p | p.1 ≤ p.2}.indicator fun p ↦ Q p.1
  set G : ℝ × ℝ → ℝ := {p | p.2 < p.1}.indicator fun p ↦ Q p.2
  have hFi : Integrable F (U.prod U) :=
    (hQ.comp_fst U).indicator (measurableSet_le measurable_fst measurable_snd)
  have hGi : Integrable G (U.prod U) :=
    (hQ.comp_snd U).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hF : ∫ p, F p ∂(U.prod U) = ∫ u, (∫ v in Ioc 0 u, Q v) ∂U := by
    rw [integral_prod_symm _ hFi]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hFu : (fun s ↦ F (s, u)) = (Iic u).indicator Q := by
      ext s
      simp only [F, indicator_apply, mem_ofPred_eq, mem_Iic]
    rw [hFu, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext v
    exact ⟨fun hv ↦ ⟨hv.2.1, hv.1⟩, fun hv ↦ ⟨hv.2, hv.1, hv.2.trans_lt hu.2⟩⟩
  have hG : ∫ p, G p ∂(U.prod U) = ∫ u, (∫ v in Ioc 0 u, Q v) ∂U := by
    rw [integral_prod _ hGi]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hGu : (fun t ↦ G (u, t)) = (Iio u).indicator Q := by
      ext t
      simp only [G, indicator_apply, mem_ofPred_eq, mem_Iio]
    rw [hGu, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      integral_Ioc_eq_integral_Ioo]
    congr 2
    ext v
    exact ⟨fun hv ↦ ⟨hv.2.1, hv.1⟩, fun hv ↦ ⟨hv.2, hv.1, hv.2.trans hu.2⟩⟩
  calc ∫ z, min z.1 z.2 ∂(μ.prod μ) = ∫ p, min (Q p.1) (Q p.2) ∂(U.prod U) := by
        rw [← hmp.map_eq, integral_map hmp.aemeasurable (by fun_prop)]
        simp only [Prod.map_fst, Prod.map_snd, U, Q]
    _ = ∫ p, (F p + G p) ∂(U.prod U) := by
        rw [hUdef, Measure.prod_restrict]
        refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
        obtain h | h := le_or_gt p.1 p.2
        · simp [F, G, h, monotoneOn_quantile μ hp.1 hp.2 h, Q]
        · simp [F, G, h, monotoneOn_quantile μ hp.2 hp.1 h.le, Q]
    _ = 2 * ∫ u, (∫ v in Ioc 0 u, Q v) ∂U := by rw [integral_add hFi hGi, hF, hG, two_mul]

end MeasureTheory.Measure
