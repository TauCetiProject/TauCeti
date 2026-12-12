/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The Hellinger integral near order one

As the order increases to one, the Hellinger integral tends to the total mass of the part
of the first measure absolutely continuous with respect to the second. In particular, for
probability measures this limit is one exactly when the first measure is absolutely
continuous with respect to the second. This distinction is essential when taking the
order-one limit of the Rényi divergence.

The domination used here is `r ^ α ≤ 1 + r` for `0 ≤ α ≤ 1`, with `r = dP/dQ`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, proof of Theorem 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- As the order increases to one, the Hellinger integral of two finite measures tends to
the mass of the absolutely continuous part of the first measure relative to the second. -/
theorem tendsto_hellingerIntegral_nhdsLT_one (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    Tendsto (fun α : ℝ ↦ hellingerIntegral α P Q) (𝓝[<] 1)
      (𝓝 (∫⁻ x, P.rnDeriv Q x ∂Q)) := by
  have hpos : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 < α :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ α : ℝ in 𝓝[<] 1, α < 1 := self_mem_nhdsWithin
  have hlim := tendsto_lintegral_filter_of_dominated_convergence
    (μ := Q) (l := 𝓝[<] (1 : ℝ))
    (F := fun α x ↦ P.rnDeriv Q x ^ α) (f := P.rnDeriv Q)
    (fun x ↦ 1 + P.rnDeriv Q x) (Eventually.of_forall fun _ ↦ by fun_prop) ?_ ?_ ?_
  · exact hlim.congr' (hlt.mono fun α hα ↦
      (hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα)).symm)
  · filter_upwards [hpos, hlt] with α hα0 hα1
    exact ae_of_all _ fun x ↦ by
      rcases le_total (P.rnDeriv Q x) 1 with hx | hx
      · exact (ENNReal.rpow_le_one hx hα0.le).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hα1.le).trans
          (by simp)
  · rw [lintegral_add_left measurable_const, lintegral_one]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top Q univ,
      (Measure.lintegral_rnDeriv_lt_top P Q).ne⟩
  · filter_upwards [P.rnDeriv_lt_top Q] with x hx
    have h := ENNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_const_nhds.nnrpow
      (continuousWithinAt_id.tendsto : Tendsto (fun α : ℝ ↦ α) (𝓝[<] 1) (𝓝 1))
      (x := (P.rnDeriv Q x).toNNReal) (.inr zero_lt_one))
    have h' : Tendsto (fun α : ℝ ↦ (((P.rnDeriv Q x).toNNReal ^ α : ℝ≥0) : ℝ≥0∞))
        (𝓝[<] 1) (𝓝 (P.rnDeriv Q x)) := by
      simpa only [Function.comp_def, id_eq, NNReal.rpow_one, ENNReal.coe_toNNReal hx.ne] using h
    exact h'.congr' (hpos.mono fun α hα ↦ by
      rw [ENNReal.coe_rpow_of_nonneg _ hα.le, ENNReal.coe_toNNReal hx.ne])

end TauCeti
