/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Prod.MonotoneMin

/-!
# Integrals of the quantile function

For an integrable law `μ` on `ℝ`, the quantile function `Q = μ.quantile` is integrable on the
closed interval `[0, 1]` of levels. For every law `μ`, the mean of the smaller of two independent
draws from `μ` is `2 ∫_0^1 ∫_(0,u] Q(v) dv du`: by inverse transform sampling the two draws are
`Q s` and `Q t` for independent uniform levels `s` and `t`, and the smaller one is `Q` at the
smaller level, so the identity is `MonotoneOn.integral_min_prod_restrict_Ioo` for `Q`. Since
`|x - y| = x + y - 2 min(x, y)`, this also gives the mean absolute difference of the two draws from
an integrable law.

## Main results

* `MeasureTheory.Measure.integrableOn_quantile_Icc`: the quantile function of an integrable law is
  integrable on `[0, 1]`.
* `MeasureTheory.Measure.integral_min_prod_self_eq`:
  `∫ min(x, y) d(μ ⊗ μ) = 2 ∫_0^1 ∫_(0,u] Q(v) dv du`.
* `MeasureTheory.Measure.integral_abs_sub_prod_self_eq`:
  `∫ |x - y| d(μ ⊗ μ) = 2 ∫ x dμ - 4 ∫_0^1 ∫_(0,u] Q(v) dv du`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.Measure

/-- The quantile function of an integrable law is integrable on the closed interval `[0, 1]`. -/
theorem integrableOn_quantile_Icc (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable id μ) : IntegrableOn μ.quantile (Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioo).2 ((integrableOn_quantile_iff μ).2 hμ)

/-- The mean of the smaller of two independent draws from a law `μ`, through its quantile function
`Q`: `∫ min(x, y) d(μ ⊗ μ) = 2 ∫_0^1 ∫_(0,u] Q(v) dv du`. No integrability is assumed: both sides
are `0` if the minimum is not integrable. -/
theorem integral_min_prod_self_eq (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    ∫ z, min z.1 z.2 ∂(μ.prod μ) =
      2 * ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioc 0 u, μ.quantile v := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · simp
  have hmp := (measurePreserving_quantile μ).prod (measurePreserving_quantile μ)
  rw [← (monotoneOn_quantile μ).integral_min_prod_restrict_Ioo]
  conv_lhs => rw [← hmp.map_eq]
  exact integral_map hmp.aemeasurable (by fun_prop)

/-- **The mean absolute difference through the quantile function**: for an integrable law with
quantile function `Q`, `∫ |x - y| d(μ ⊗ μ) = 2 ∫ x dμ - 4 ∫_0^1 ∫_(0,u] Q(v) dv du`. -/
theorem integral_abs_sub_prod_self_eq (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    ∫ z, |z.1 - z.2| ∂(μ.prod μ) =
      2 * ∫ x, x ∂μ - 4 * ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioc 0 u, μ.quantile v := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · simp
  have h₁ : Integrable (fun z : ℝ × ℝ ↦ z.1) (μ.prod μ) := hμ.comp_fst μ
  have h₂ : Integrable (fun z : ℝ × ℝ ↦ z.2) (μ.prod μ) := hμ.comp_snd μ
  have habs (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rw [← max_sub_min_eq_abs', ← max_add_min x y]
    ring
  have hsum : Integrable (fun z : ℝ × ℝ ↦ z.1 + z.2) (μ.prod μ) := h₁.add h₂
  have hmin : Integrable (fun z : ℝ × ℝ ↦ 2 * min z.1 z.2) (μ.prod μ) := (h₁.inf h₂).const_mul 2
  simp_rw [habs]
  rw [integral_sub hsum hmin, integral_add h₁ h₂, integral_const_mul,
    integral_min_prod_self_eq μ, integral_fun_fst (fun x : ℝ ↦ x),
    integral_fun_snd (fun x : ℝ ↦ x)]
  simp only [probReal_univ, one_smul]
  ring

end MeasureTheory.Measure
