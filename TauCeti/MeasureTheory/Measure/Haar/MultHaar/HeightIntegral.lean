/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Integrating prefix integrals over heights against `dt / t`

For a function `ψ ≥ 0` on the positive reals with prefix integrals `a(r) = ∫₀ʳ ψ(v) dv / v` and a
measurable `b ≥ 0`, the sets `{r > 0 | a(r) < t b(r)}` grow with the
height `t`. Integrating `t ^ (-θ P)` times the integral of `a ^ (P - 1) ψ` over these sets against
`dt / t` and exchanging the integrals in `t` and `r` gives, for `θ > 0`, `P > 1` and
`Q = (1 - θ) P`, the bound
`(θ P)⁻¹ ∫ (r ^ (-θ) a(r)) ^ (Q - 1) r ^ (-θ) ψ(r) (r ^ (1 - θ) b(r)) ^ (θ P) dr / r`
(`TauCeti.lintegral_rpow_mul_setLIntegral_le`). Together with
`TauCeti.rpow_le_mul_setLIntegral_of_le_two_mul` this is the integration step of the comparison of
the `K`-method with the second mean for unequal exponents.

## Main results

* `TauCeti.lintegral_rpow_mul_setLIntegral_le`: the exchange of the integrals in `t` and `r`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **Exchanging the integrals.** For `θ > 0`, `P > 1`, `Q = (1 - θ) P` and a measurable
`b`, with `a(r) = ∫₀ʳ ψ(v) dv / v`, the integral against
`t ^ (-θ P) dt / t` of the integrals of `a ^ (P - 1) ψ` over the sets `{r > 0 | a(r) < t b(r)}`
of `TauCeti.rpow_le_mul_setLIntegral_of_le_two_mul` is at most `(θ P)⁻¹` times
`∫ (r ^ (-θ) a(r)) ^ (Q - 1) r ^ (-θ) ψ(r) (r ^ (1 - θ) b(r)) ^ (θ P) dr / r`. -/
theorem lintegral_rpow_mul_setLIntegral_le {θ : ℝ} {ψ : ℝ → ℝ≥0∞}
    (hψ : AEMeasurable ψ multHaar) (hθ : 0 < θ) {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    {P Q : ℝ} (hP : 1 < P)
    (hQP : Q = (1 - θ) * P) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P))) * ∫⁻ r in {r | 0 < r ∧
        ∫⁻ v in Ioc 0 r, ψ v ∂multHaar < ENNReal.ofReal t * b r},
        (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P - 1) * ψ r ∂multHaar ∂multHaar ≤
      ENNReal.ofReal (θ * P)⁻¹ * ∫⁻ r, (ENNReal.ofReal (r ^ (-θ)) *
        ∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (Q - 1) * (ENNReal.ofReal (r ^ (-θ)) * ψ r) *
          (ENNReal.ofReal (r ^ (1 - θ)) * b r) ^ (θ * P) ∂multHaar := by
  set a : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ r in Ioc 0 s, ψ r ∂multHaar
  have ha_mono : Monotone a := monotone_setLIntegral_Ioc ψ 0
  have hR : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ a q.2 < ENNReal.ofReal q.1 * b q.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt
      (ha_mono.measurable.comp measurable_snd)
      (measurable_fst.ennreal_ofReal.mul (hb.comp measurable_snd)))
  have hθP : 0 < θ * P := mul_pos hθ (by linarith)
  refine (lintegral_mul_setLIntegral_eq (R := fun t r ↦ 0 < r ∧ a r < ENNReal.ofReal t * b r) hR
    ((ha_mono.measurable.pow_const _).aemeasurable.mul hψ)
    (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(θ * P)))).aemeasurable).trans_le ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_pos_multHaar] with r hr
  simp only [hr, true_and, Pi.mul_apply]
  exact (mul_le_mul_left (lintegral_indicator_lt_mul_rpow_neg_multHaar_le hθP (a r) (b r)) _).trans
    (ENNReal.ofReal_mul_rpow_neg_mul_le hr hθP (by rw [hQP]; ring) (by rw [hQP]; ring) _ _ _)

end TauCeti
