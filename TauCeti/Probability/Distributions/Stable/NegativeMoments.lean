/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Distributions.Stable.Positive
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
import TauCeti.Analysis.CompletelyMonotone.Laplace.NegativeMoment

/-!
# Negative moments of the positive stable laws

The positive stable law of index `α ∈ (0, 1)` with Laplace transform `λ ↦ exp (-c λ ^ α)`, `c > 0`,
has finite moments of every negative order. They are the Mellin integrals of the Laplace transform,

`∫ x ^ (-q) = c ^ (-q / α) Γ(q / α + 1) / Γ(q + 1)`, `q ≥ 0`.

## Main results

* `TauCeti.Probability.integral_rpow_neg_positiveStableMeasure`: the moments of order `-q`, `q ≥ 0`.
* `TauCeti.Probability.integrable_rpow_neg_positiveStableMeasure`: they are finite.
* `TauCeti.Probability.mul_integral_rpow_neg_positiveStableMeasure_Gamma`: for `c = Γ(1 - α)`, the
  moment of order `-α` is `sin(πα) / (πα)`.
* `TauCeti.Probability.tendsto_setIntegral_Ioc_rpow_neg_positiveStableMeasure`: the moment of order
  `-q` is the limit of the integrals over `(δ, 1/δ]` as
  `δ → 0⁺`;
  `TauCeti.Probability.tendsto_mul_setIntegral_Ioc_rpow_neg_positiveStableMeasure_Gamma` is the
  case `c = Γ(1 - α)`, `q = α`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced
  Mathematics 68, Cambridge University Press, Cambridge, 1999, Example 25.10.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {α c q : ℝ}

/-- The moments of order `-q` of the positive stable law, as Lebesgue integrals over `[0, ∞)`. -/
private theorem lintegral_rpow_neg_map_toNNReal_positiveStableMeasure (hα : α ∈ Ioo 0 1)
    (hc : 0 < c) (hq : 0 ≤ q) :
    ∫⁻ p, (p : ℝ≥0∞) ^ (-q) ∂(positiveStableMeasure α c).map Real.toNNReal =
      ENNReal.ofReal (c ^ (-q / α) * (Real.Gamma (q / α + 1) / Real.Gamma (q + 1))) :=
  RepresentsLaplace.lintegral_rpow_neg_of_exp_neg_mul_rpow
    (representsLaplace_iff.2 ⟨inferInstance, fun _ ht ↦
      (laplaceTransform_map_toNNReal_positiveStableMeasure hα hc.le ht).symm⟩) hα.1 hc hq

/-- **Negative moments of the positive stable laws**:
`∫ x ^ (-q) = c ^ (-q / α) Γ(q / α + 1) / Γ(q + 1)` for `q ≥ 0`. -/
theorem integral_rpow_neg_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 < c) (hq : 0 ≤ q) :
    ∫ x, x ^ (-q) ∂positiveStableMeasure α c =
      c ^ (-q / α) * (Real.Gamma (q / α + 1) / Real.Gamma (q + 1)) := by
  have hv := lintegral_rpow_neg_map_toNNReal_positiveStableMeasure hα hc hq
  have hα0 := hα.1
  have hcoe (p : ℝ≥0) : (p : ℝ) ^ (-q) = ((p : ℝ≥0∞) ^ (-q)).toReal := by
    rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal]
  rw [← integral_map_toNNReal_of_ae_nonneg (ae_nonneg_positiveStableMeasure hα hc.le)]
  simp_rw [hcoe]
  rw [integral_toReal (by fun_prop) (ae_lt_top (by fun_prop) (hv.trans_ne ENNReal.ofReal_ne_top)),
    hv, ENNReal.toReal_ofReal (by positivity)]

/-- The positive stable laws have finite moments of all negative orders. -/
theorem integrable_rpow_neg_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 < c) (hq : 0 ≤ q) :
    Integrable (fun x ↦ x ^ (-q)) (positiveStableMeasure α c) := by
  have hα0 := hα.1
  refine .of_integral_ne_zero ?_
  rw [integral_rpow_neg_positiveStableMeasure hα hc hq]
  positivity

/-- For `c = Γ(1 - α)`, the moment of order `-α` of the positive stable law, multiplied by `α`, is
`sin(πα) / π`. -/
theorem mul_integral_rpow_neg_positiveStableMeasure_Gamma (hα : α ∈ Ioo 0 1) :
    α * ∫ x, x ^ (-α) ∂positiveStableMeasure α (Real.Gamma (1 - α)) =
      Real.sin (Real.pi * α) / Real.pi := by
  have hα0 := hα.1
  have hΓ' := Real.Gamma_pos_of_pos (sub_pos.2 hα.2)
  rw [integral_rpow_neg_positiveStableMeasure hα hΓ' hα0.le, neg_div, div_self hα0.ne',
    Real.rpow_neg_one, one_add_one_eq_two, Real.Gamma_two, Real.Gamma_add_one hα0.ne']
  rw [← inv_div Real.pi, ← Real.Gamma_mul_Gamma_one_sub]
  field_simp

/-- The moment of order `-q`, `q ≥ 0`, of a positive stable law is the limit of the integrals of
`x ^ (-q)` over `(δ, 1/δ]` as `δ → 0⁺`. -/
theorem tendsto_setIntegral_Ioc_rpow_neg_positiveStableMeasure (hα : α ∈ Ioo 0 1) (hc : 0 < c)
    (hq : 0 ≤ q) :
    Tendsto (fun δ ↦ ∫ x in Ioc δ δ⁻¹, x ^ (-q) ∂positiveStableMeasure α c) (𝓝[>] 0)
      (𝓝 (∫ x, x ^ (-q) ∂positiveStableMeasure α c)) := by
  have hcover : AECover (positiveStableMeasure α c) (𝓝[>] 0) fun δ : ℝ ↦ Ioc δ δ⁻¹ := by
    refine ⟨?_, fun _ ↦ measurableSet_Ioc⟩
    filter_upwards [ae_pos_positiveStableMeasure hα hc] with x hx
    filter_upwards [Ioo_mem_nhdsGT (lt_min hx (inv_pos.2 hx))] with δ hδ
    have h1 := lt_min_iff.1 hδ.2
    exact ⟨h1.1, (le_inv_comm₀ hδ.1 hx).1 h1.2.le⟩
  exact hcover.integral_tendsto_of_countably_generated
    (integrable_rpow_neg_positiveStableMeasure hα hc hq)

/-- For `c = Γ(1 - α)`, the integrals of `α x ^ (-α)` over `(δ, 1/δ]` tend to `sin(πα) / π` as
`δ → 0⁺`. -/
theorem tendsto_mul_setIntegral_Ioc_rpow_neg_positiveStableMeasure_Gamma (hα : α ∈ Ioo 0 1) :
    Tendsto (fun δ ↦ α * ∫ x in Ioc δ δ⁻¹, x ^ (-α) ∂positiveStableMeasure α (Real.Gamma (1 - α)))
      (𝓝[>] 0) (𝓝 (Real.sin (Real.pi * α) / Real.pi)) := by
  rw [← mul_integral_rpow_neg_positiveStableMeasure_Gamma hα]
  exact (tendsto_setIntegral_Ioc_rpow_neg_positiveStableMeasure hα
    (Real.Gamma_pos_of_pos (sub_pos.2 hα.2)) hα.1.le).const_mul α

end TauCeti.Probability
