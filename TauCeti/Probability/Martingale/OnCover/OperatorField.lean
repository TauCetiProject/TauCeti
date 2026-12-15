/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField

/-!
# Pairing martingales on a cover with operator fields

Pairing a martingale on a cover (`TauCeti.MartingaleOnCover`) with an operator field whose orbits
are measurable at an earlier level gives the same integral at both levels, and increments are
orthogonal to such fields (`TauCeti.MartingaleOnCover.integral_clm_apply_eq`,
`TauCeti.MartingaleOnCover.integral_clm_apply_sub_eq_zero`). Only the pairing has to be
integrable. Both rest on pulling such a field through a relative conditional expectation
(`TauCeti.IsRelativeCondExp.clm_apply_of_forall`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §3.1.
-/

public section

open MeasureTheory

namespace TauCeti

namespace MartingaleOnCover

variable {Ω E F ι : Type*} [Preorder ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ℱ : Filtration ι m} {f : ι → Ω → E} {i j : ι} {V : Ω → E →L[ℝ] F}

/-- **Testing against an earlier-measurable operator field.** If the orbits `ω ↦ V ω x` are
strongly measurable at level `i ≤ j` and `ω ↦ V ω (f j ω)` is integrable, then pairing `V` with
the levels `i` and `j` gives the same integral. The field need not be bounded or measurable for
the operator norm, and the levels need not be integrable. -/
theorem integral_clm_apply_eq (hf : MartingaleOnCover f ℱ μ) (hij : i ≤ j)
    (hV : ∀ x, StronglyMeasurable[ℱ i] fun ω ↦ V ω x)
    (hVf : Integrable (fun ω ↦ V ω (f j ω)) μ) :
    ∫ ω, V ω (f i ω) ∂μ = ∫ ω, V ω (f j ω) ∂μ := by
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  simpa only [setIntegral_univ] using
    ((hf.isRelativeCondExp hij).clm_apply_of_forall (hf.sigmaIntegrable hij) hV
      ).setIntegral_eq_of_integrableOn MeasurableSet.univ hVf.integrableOn

/-- **Orthogonality of increments to earlier-measurable operator fields.** If the orbits
`ω ↦ V ω x` are strongly measurable at level `i ≤ j` and `ω ↦ V ω (f j ω - f i ω)` is
integrable, then its integral vanishes. Neither level needs to be integrable. -/
theorem integral_clm_apply_sub_eq_zero (hf : MartingaleOnCover f ℱ μ) (hij : i ≤ j)
    (hV : ∀ x, StronglyMeasurable[ℱ i] fun ω ↦ V ω x)
    (hVf : Integrable (fun ω ↦ V ω (f j ω - f i ω)) μ) :
    ∫ ω, V ω (f j ω - f i ω) ∂μ = 0 := by
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  have h := ((hf.isRelativeCondExp_sub hij).clm_apply_of_forall
    ((hf.sigmaIntegrable hij).sub (hf.sigmaIntegrable le_rfl)) hV).setIntegral_eq_of_integrableOn
      MeasurableSet.univ hVf.integrableOn
  simpa only [setIntegral_univ, Pi.zero_apply, map_zero, integral_zero, Pi.sub_apply] using h.symm

end MartingaleOnCover

end TauCeti
