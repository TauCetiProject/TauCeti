/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.ContinuousOn
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.NhdsLTOne

/-!
# Continuity of the Hellinger integral in the order

The Hellinger integral of σ-finite measures is continuous on the set of positive orders at which it
is finite, up to the end points that belong to this set, except at the order one when the first
measure is not absolutely continuous with respect to the second.

As the order increases to one, the Hellinger integral tends to the total mass of the part
of the first measure absolutely continuous with respect to the second. In particular, for
probability measures this limit is one exactly when the first measure is absolutely
continuous with respect to the second. This distinction is essential when taking the
order-one limit of the Rényi divergence.

Below order one the Hellinger integral is `∫⁻ (dP/dQ) ^ α dQ`, so the limit is
`TauCeti.tendsto_lintegral_rpow_nhdsLT_one` applied to `dP/dQ`.

## Main results

* `TauCeti.continuousOn_hellingerIntegral`: continuity in the order.
* `TauCeti.tendsto_hellingerIntegral_nhdsLT_one`: the left limit at order one.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, proof of Theorem 5.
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

/-- The Hellinger integral is a continuous function of the order on the set of positive orders at
which it is finite, the order `1` being excluded unless `P ≪ Q`. If `Q` is finite, the left limit
at `1` is the mass of the part of `P` absolutely continuous with respect to `Q`
(`TauCeti.tendsto_hellingerIntegral_nhdsLT_one`), while the value at `1` is the mass of `P`. -/
theorem continuousOn_hellingerIntegral {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q] :
    ContinuousOn (fun α : ℝ ↦ hellingerIntegral α P Q)
      {α : ℝ | 0 < α ∧ (α ≠ 1 ∨ P ≪ Q) ∧ hellingerIntegral α P Q ≠ ∞} := by
  have heq : EqOn (fun α : ℝ ↦ hellingerIntegral α P Q) (fun α ↦ ∫⁻ x, P.rnDeriv Q x ^ α ∂Q)
      {α : ℝ | 0 < α ∧ (α ≠ 1 ∨ P ≪ Q) ∧ hellingerIntegral α P Q ≠ ∞} := by
    rintro α ⟨-, h, hfin⟩
    refine hellingerIntegral_eq_lintegral_rnDeriv_rpow ?_
    by_contra! hn
    exact hfin (hellingerIntegral_eq_top_of_not_absolutelyContinuous
      (hn.1.lt_of_ne' (h.resolve_right hn.2)) hn.2)
  refine ContinuousOn.congr ?_ heq
  exact (P.measurable_rnDeriv Q).aemeasurable.continuousOn_lintegral_rpow.mono
    fun α hα ↦ ⟨hα.1, (heq hα).symm.trans_ne hα.2.2⟩

end TauCeti
