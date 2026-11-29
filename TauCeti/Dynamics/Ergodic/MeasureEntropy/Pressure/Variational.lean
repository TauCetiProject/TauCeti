/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Decomposition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Upper
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The variational principle for map pressure

The topological pressure of a continuous map on a compact metric space is the supremum of
the extended free energies of its invariant probabilities. Ergodic decomposition preserves
entropy as a lower Lebesgue integral and the potential integral as an ordinary integral.
Consequently the same supremum can be taken over ergodic invariant probabilities, even
when the pressure is infinite. The zero potential gives both forms for topological entropy.
-/

public section

open Dynamics MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The variational principle for pressure of a continuous map on a compact metric space. -/
theorem topologicalPressure_eq_iSup_measureEntropy_add_integral {T : X → X} {F : X → ℝ}
    (hT : Continuous T) (hF : Continuous F) :
    topologicalPressure T F = ⨆ ν ∈ invariantProbabilities T,
      (measureEntropy (ν : Measure X) T : EReal) + (∫ x, F x ∂(ν : Measure X)) := by
  refine le_antisymm (topologicalPressure_le_iSup_measureEntropy_add_integral hT hF) ?_
  exact iSup₂_le fun ν hν ↦
    measureEntropy_add_integral_le_topologicalPressure (mem_invariantProbabilities.1 hν) hT hF

/-- The topological entropy of a continuous map on a compact metric space is the supremum
of the measure entropies of its invariant probabilities. -/
theorem coverEntropy_eq_iSup_measureEntropy {T : X → X} (hT : Continuous T) :
    coverEntropy T univ =
      ⨆ ν ∈ invariantProbabilities T, (measureEntropy (ν : Measure X) T : EReal) := by
  simpa using
    (topologicalPressure_eq_iSup_measureEntropy_add_integral (F := 0) hT continuous_const)

/-- The topological pressure is the supremum of free energies of the ergodic
invariant probabilities. This includes infinite pressure. -/
theorem topologicalPressure_eq_iSup_ergodic_measureEntropy_add_integral {T : X → X} {F : X → ℝ}
    (hT : Continuous T) (hF : Continuous F) :
    topologicalPressure T F = ⨆ ν : ProbabilityMeasure X, ⨆ (_ : Ergodic T (ν : Measure X)),
      (measureEntropy (ν : Measure X) T : EReal) + (∫ x, F x ∂(ν : Measure X)) := by
  rw [topologicalPressure_eq_iSup_measureEntropy_add_integral hT hF]
  refine le_antisymm (iSup₂_le fun ν hν ↦ ?_) ?_
  · let S := ⨆ ν : ProbabilityMeasure X, ⨆ (_ : Ergodic T (ν : Measure X)),
      (measureEntropy (ν : Measure X) T : EReal) + (∫ x, F x ∂(ν : Measure X))
    by_contra! hs
    obtain ⟨c, hSc, hc⟩ := EReal.exists_between_coe_real (show S < _ from hs)
    let μ : Measure X := ν
    let G (x : X) := ∫ y, F y ∂ergodicComponentKernel μ T x
    have hμ : MeasurePreserving T μ μ := mem_invariantProbabilities.1 hν
    have hFi : Integrable F μ :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hG : Integrable G μ := hFi.integral_condExpKernel
    have hGmean : ∫ x, G x ∂μ = ∫ x, F x ∂μ :=
      (integral_congr_ae (condExp_invariants_ae_eq_integral_ergodicComponentKernel
        (T := T) hFi).symm).trans (integral_condExp (invariants_le T))
    have he : ∀ᵐ x ∂μ,
        (measureEntropy (ergodicComponentKernel μ T x) T : EReal) + (G x : EReal) ≤ c := by
      filter_upwards [hμ.ae_ergodic_ergodicComponentKernel] with x hx
      let νx : ProbabilityMeasure X := ⟨ergodicComponentKernel μ T x, inferInstance⟩
      exact (le_iSup₂_of_le νx hx le_rfl : _ ≤ S).trans hSc.le
    exact hc.not_ge (by
      simpa only [← hμ.measureEntropy_eq_lintegral_ergodicComponentKernel, hGmean] using
        lintegral_add_integral_le_of_ae hG he)
  · exact iSup₂_le fun ν hν ↦ le_iSup₂_of_le ν
      (mem_invariantProbabilities.2 hν.toMeasurePreserving) le_rfl

/-- Topological entropy is the supremum of entropy over ergodic invariant probabilities. -/
theorem coverEntropy_eq_iSup_ergodic_measureEntropy {T : X → X} (hT : Continuous T) :
    coverEntropy T univ =
      ⨆ ν : ProbabilityMeasure X, ⨆ (_ : Ergodic T (ν : Measure X)),
        (measureEntropy (ν : Measure X) T : EReal) := by
  simpa using
    (topologicalPressure_eq_iSup_ergodic_measureEntropy_add_integral (F := 0) hT continuous_const)

end TauCeti
