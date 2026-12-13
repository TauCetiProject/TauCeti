/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pettis.VectorMeasure
public import TauCeti.MeasureTheory.VectorMeasure.Exhaustion
import TauCeti.MeasureTheory.Integral.Pettis.SigmaFinite

/-!
# Finite-measure approximation of Pettis set integrals

The vector measure of a Pettis integrable function is carried by one measurable set of
σ-finite measure. Consequently the Pettis integrals over the finite-measure subsets of any
measurable set converge in norm, directed by inclusion, to its Pettis integral. This applies
to arbitrary reference measures and does not require Bochner integrability.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Chapter II, §3 (Pettis integration).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti.PettisIntegrable

variable {S 𝕜 X : Type*} [MeasurableSpace S] [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure S} {f : S → X}

/-- All Pettis set integrals are unchanged by restriction to one σ-finite carrier. -/
theorem exists_sigmaFinite_restrict_pettisVectorMeasure_eq_self (hf : PettisIntegrable 𝕜 f μ) :
    ∃ C, MeasurableSet C ∧ SigmaFinite (μ.restrict C) ∧
      (pettisVectorMeasure f μ hf).restrict C = pettisVectorMeasure f μ hf := by
  obtain ⟨C, -, hC, hσ, hzero⟩ := exists_sigmaFinite_forall_ae_restrict_strongDual_apply_eq_zero
    hf.weaklyIntegrable.integrable_apply (fun _ h _ ↦ hf.exists_strongDual_apply_eq_setIntegral h)
    MeasurableSet.univ
  refine ⟨C, hC, hσ, VectorMeasure.ext fun A hA ↦ ?_⟩
  rw [VectorMeasure.restrict_apply _ hC hA]
  apply (hA.inter hC).pettisVectorMeasure_apply_eq_iff.2
  intro ℓ
  have hz := ae_restrict_of_ae_restrict_of_subset
    (sdiff_subset_sdiff_left (subset_univ A) : A \ C ⊆ univ \ C) (hzero ℓ)
  rw [hA.strongDual_pettisVectorMeasure_apply,
    ← integral_inter_add_sdiff hC (hf.weaklyIntegrable.integrable_apply ℓ).integrableOn,
    integral_eq_zero_of_ae hz, add_zero]

/-- The net of Pettis integrals over finite-measure truncations of a measurable set converges
in norm to the Pettis integral over that set. The truncations range over all finite-measure
subsets, since intersecting with the given set fixes each such subset. -/
theorem tendsto_pettisIntegral_inter_finiteMeasuredSets (hf : PettisIntegrable 𝕜 f μ)
    {A : Set S} (hA : MeasurableSet A) :
    Tendsto (fun B : FiniteMeasuredSets μ ↦ pettisIntegral 𝕜 (μ.restrict (A ∩ B)) f)
      atTop (𝓝 (pettisIntegral 𝕜 (μ.restrict A) f)) := by
  obtain ⟨C, hC, hσ, hrestrict⟩ := hf.exists_sigmaFinite_restrict_pettisVectorMeasure_eq_self
  rw [← hA.pettisVectorMeasure_apply (hf := hf)]
  have hlim :=
    (pettisVectorMeasure f μ hf).tendsto_inter_finiteMeasuredSets (μ := μ) hC hrestrict hA
  exact hlim.congr fun B ↦ (hA.inter B.measurableSet).pettisVectorMeasure_apply

end TauCeti.PettisIntegrable
