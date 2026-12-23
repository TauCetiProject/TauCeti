/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Pythagoras for relative conditional expectations

The relative conditional expectation of a square-integrable Hilbert-valued function is
orthogonal to its conditioning error. Consequently its squared `L²` seminorm and that of the
error add up to the squared seminorm of the original function. Unlike a statement using the
integrable conditional expectation, this applies to `L²` functions outside `L¹` on infinite
measure spaces. This identity gives the energy balance for Hilbert-valued martingales on covers.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 3.5.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.IsRelativeCondExp

variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H]

include 𝕜 in
/-- The squared `L²` seminorm of a Hilbert-valued function splits into the squared seminorms of
its relative conditional expectation and its conditioning error. The conditioning level is
σ-finite; the ambient measure may be infinite and the function need not be integrable. -/
theorem eLpNorm_sq_eq_add_eLpNorm_sub_sq {hm : m ≤ m₀} [SigmaFinite (μ.trim hm)]
    {f g : Ω → H} (h : IsRelativeCondExp hm μ f g) (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = eLpNorm g 2 μ ^ 2 + eLpNorm (f - g) 2 μ ^ 2 := by
  have hg := h.memLp one_le_two hf
  have hinner : ⟪hg.toLp g, (hf.sub hg).toLp (f - g)⟫_𝕜 = 0 := by
    rw [L2.inner_toLp]
    refine (integral_congr_ae ?_).trans
      (h.integral_inner_sub_eq_zero (hf.sigmaIntegrable hm one_le_two) h.aestronglyMeasurable)
    filter_upwards [hg.coeFn_toLp] with ω hω
    simp only [hω, Pi.sub_apply]
  have heq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
  simp only [← MemLp.toLp_add, Lp.norm_toLp, add_sub_cancel] at heq
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp [hf.eLpNorm_ne_top])
    (by simp [hg.eLpNorm_ne_top, (hf.sub hg).eLpNorm_ne_top]),
    ENNReal.toReal_add (by simp [hg.eLpNorm_ne_top]) (by simp [(hf.sub hg).eLpNorm_ne_top])]
  simpa only [sq, ENNReal.toReal_mul] using heq

end TauCeti.IsRelativeCondExp
