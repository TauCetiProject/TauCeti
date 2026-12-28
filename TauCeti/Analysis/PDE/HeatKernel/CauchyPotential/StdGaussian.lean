/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The Cauchy heat potential as an average over the standard Gaussian law

On a finite-dimensional real inner product space the standard Gaussian law scaled by `√v`, `v > 0`,
has the heat kernel at time `v / 2` as its density. So the Cauchy heat potential of `g` at time
`v / 2` and at the point `x` is the expectation of `g (x + √v Z)` for a standard Gaussian variable
`Z` (`TauCeti.integral_comp_add_map_sqrt_smul_stdGaussian`). On the line,
`TauCeti.heatCauchyPotential_eq_integral_gaussianReal` is a similar formula for a variable of
variance two.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti

/-- On a finite-dimensional real inner product space, averaging `g (x + z)` over the standard
Gaussian law of `z` scaled by `√v` is applying the heat semigroup at time `v / 2`. No regularity of
`g` is assumed. For `v ≤ 0` the scaled law is the Dirac measure at `0`. -/
theorem integral_comp_add_map_sqrt_smul_stdGaussian {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (v : ℝ) (x : E) :
    ∫ z, g (x + z) ∂(stdGaussian E).map (√v • ·) = heatCauchyPotential g (v / 2) x := by
  by_cases hF : CompleteSpace F
  swap
  · rw [heatCauchyPotential_eq_zero_of_not_completeSpace hF, integral_of_not_completeSpace hF,
      Pi.zero_apply]
  rcases le_or_gt v 0 with hv | hv
  · simp [sqrt_eq_zero_of_nonpos hv, heatCauchyPotential_of_nonpos g (by linarith : v / 2 ≤ 0),
      Measure.map_const]
  have hK (z : E) : (2 * π * √v ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      exp (-‖z‖ ^ 2 / (2 * √v ^ 2)) = heatKernel (v / 2) z := by
    rw [heatKernel_apply, sq_sqrt hv.le, show 4 * π * (v / 2) = 2 * π * v by ring,
      show 4 * (v / 2) = 2 * v by ring]
  rw [Probability.map_smul_stdGaussian_eq_withDensity_norm E (sqrt_pos.2 hv).ne']
  simp only [hK]
  rw [MeasureTheory.integral_withDensity_ofReal
      (contDiff_heatKernel (k := 0) _).continuous.aemeasurable
      (.of_forall fun z ↦ (heatKernel_pos (half_pos hv) z).le),
    heatCauchyPotential_eq_integral g (half_pos hv),
    ← integral_add_left_eq_self (fun z ↦ heatKernel (v / 2) (x - z) • g z) x]
  simp only [sub_add_cancel_left, heatKernel_neg]

end TauCeti
