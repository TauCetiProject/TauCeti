/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Majorization
public import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of the radial Burkholder function

The radial Burkholder function evaluated at the norms of two `Lᵖ` functions is integrable
for every real `p ≥ 1`. The measure is arbitrary, and the fibres need only be seminormed
additive groups. In particular, neither Hilbert structure nor completeness or separability
is needed for this integrability step.

This supplies the integrable majorant used when integrating the affine support in
Hilbert-space differential subordination. The pointwise growth constant depends only
on the exponent, independently of the functions and the underlying measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.MemLp

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {f : Ω → E} {g : Ω → F} {p : ℝ}

/-- The radial Burkholder function of two `Lᵖ` variables is integrable for every `p ≥ 1`,
even for an infinite measure and different seminormed fibres. -/
theorem integrable_burkholderU (hf : MemLp f (.ofReal p) μ)
    (hg : MemLp g (.ofReal p) μ) (hp : 1 ≤ p) :
    Integrable (fun ω ↦ TauCeti.burkholderU p ‖f ω‖ ‖g ω‖) μ := by
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_burkholderU_le hp
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hfi := (TauCeti.memLp_ofReal_iff_integrable_norm_rpow hp₀ hf.aestronglyMeasurable).1 hf
  have hgi := (TauCeti.memLp_ofReal_iff_integrable_norm_rpow hp₀ hg.aestronglyMeasurable).1 hg
  refine ((hfi.add hgi).const_mul (C : ℝ)).mono'
    ((TauCeti.continuous_burkholderU hp).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.norm.prodMk hg.aestronglyMeasurable.norm)) ?_
  exact .of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hC ‖f ω‖ ‖g ω‖ (norm_nonneg _) (norm_nonneg _)

end MeasureTheory.MemLp
