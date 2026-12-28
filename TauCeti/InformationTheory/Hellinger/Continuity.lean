/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.NhdsLTOne

/-!
# The Hellinger integral near the orders zero and one

As the order increases to one, the Hellinger integral tends to the total mass of the part
of the first measure absolutely continuous with respect to the second. In particular, for
probability measures this limit is one exactly when the first measure is absolutely
continuous with respect to the second. This distinction is essential when taking the
order-one limit of the Rényi divergence.

Below order one the Hellinger integral is `∫⁻ (dP/dQ) ^ α dQ`, so the limit is
`TauCeti.tendsto_lintegral_rpow_nhdsLT_one` applied to `dP/dQ`.

As the order decreases to zero, the Hellinger integral of finite measures tends to
`Q {dP/dQ > 0}`, because `(dP/dQ) ^ α` tends to the indicator function of `{dP/dQ > 0}`. This is
in general smaller than the integral of order zero, which is `Q(X)`: the convention `0 ^ 0 = 1`
makes the latter count the points where `dP/dQ = 0`. This limit is the reason why the Rényi
divergence of order zero is defined from `Q {dP/dQ > 0}`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Theorem 4 and the proof of
  Theorem 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- As the order increases to one, the Hellinger integral of a σ-finite measure relative to a
finite measure tends to the mass of the absolutely continuous part of the first measure relative
to the second, which may be infinite. -/
theorem tendsto_hellingerIntegral_nhdsLT_one {P Q : Measure X} [SigmaFinite P]
    [IsFiniteMeasure Q] :
    Tendsto (fun α : ℝ ↦ hellingerIntegral α P Q) (𝓝[<] 1)
      (𝓝 (∫⁻ x, P.rnDeriv Q x ∂Q)) :=
  (tendsto_lintegral_rpow_nhdsLT_one (P.measurable_rnDeriv Q).aemeasurable).congr'
    (eventually_mem_nhdsWithin.mono fun _ hα ↦
      (hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα)).symm)

/-- As the order decreases to zero, the Hellinger integral of finite measures `P` and `Q` tends to
the `Q`-mass of the set where the density `dP/dQ` is positive. -/
theorem tendsto_hellingerIntegral_nhdsGT_zero {P Q : Measure X} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    Tendsto (fun α : ℝ ↦ hellingerIntegral α P Q) (𝓝[>] 0) (𝓝 (Q {x | 0 < P.rnDeriv Q x})) := by
  have hm := P.measurable_rnDeriv Q
  have hlim : Tendsto (fun α : ℝ ↦ ∫⁻ x, P.rnDeriv Q x ^ α ∂Q) (𝓝[>] 0)
      (𝓝 (∫⁻ x, {x | 0 < P.rnDeriv Q x}.indicator 1 x ∂Q)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun x ↦ 1 + P.rnDeriv Q x)
      (.of_forall fun α ↦ hm.pow_const α) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
      exact ae_of_all _ fun x ↦ (ENNReal.rpow_le_rpow le_add_self hα.1.le).trans
        (ENNReal.rpow_le_self_of_one_le le_self_add hα.2.le)
    · rw [lintegral_add_left measurable_const, lintegral_one]
      exact ENNReal.add_ne_top.mpr ⟨measure_ne_top Q univ, (P.lintegral_rnDeriv_lt_top Q).ne⟩
    · filter_upwards [P.rnDeriv_lt_top Q] with x hx
      rcases eq_or_ne (P.rnDeriv Q x) 0 with h0 | h0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with α hα
        simp [h0, ENNReal.zero_rpow_of_pos hα]
      · have h := (ENNReal.continuous_const_rpow _ h0 hx.ne).tendsto 0
        simpa [indicator, pos_iff_ne_zero, h0] using h.mono_left nhdsWithin_le_nhds
  rw [lintegral_indicator_one (measurableSet_lt measurable_const hm)] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  exact (hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα.2)).symm

end TauCeti
