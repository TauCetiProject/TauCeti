/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.NhdsLTOne

/-!
# The Hellinger integral near order one

As the order increases to one, the Hellinger integral tends to the total mass of the part
of the first measure absolutely continuous with respect to the second. In particular, for
probability measures this limit is one exactly when the first measure is absolutely
continuous with respect to the second. This distinction is essential when taking the
order-one limit of the Rényi divergence.

Below order one the Hellinger integral is `∫⁻ (dP/dQ) ^ α dQ`, so the limit is
`TauCeti.tendsto_lintegral_rpow_nhdsLT_one` applied to `dP/dQ`.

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

end TauCeti
