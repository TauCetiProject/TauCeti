/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.Tweedie

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.MeasureTheory.Function.RankOne
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Conditional squared error in Gaussian denoising

Given a noisy observation `Y = c • X + s • Z` with density `p`, the Laplacian of `log p`
determines the conditional mean squared error of the posterior mean. This is the trace of
`TauCeti.Probability.tweedie_covariance`. The trace can pass through conditional expectation
because the denoising error is square integrable even for a signal with infinite variance.

## References

* B. Efron, *Tweedie's formula and selection bias*, J. Amer. Statist. Assoc. **106** (2011),
  1602–1614, equation (2.8) for the one-dimensional case with unit signal level.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Laplacian

namespace TauCeti.Probability

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {μ₀ : Measure (EuclideanSpace ℝ ι)} {X Z : Ω → EuclideanSpace ℝ ι}
  {c s : ℝ}

/-- **Tweedie's formula for the conditional squared error.** Let `X` be integrable and `Z`
independent standard Gaussian noise. For nonzero `c` and `s`, write `Y = c • X + s • Z` and
let `p` be its density. In dimension `d`, almost surely
`E[‖X - E[X | Y]‖² | Y] = (s² / c²) (d + s² Δ log p(Y))`. -/
theorem tweedie_condExp_norm_sub_sq (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hc : c ≠ 0) (hs : s ≠ 0) (hXi : Integrable X P) :
    P[fun ω ↦ ‖X ω - P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
        inferInstance] ω‖ ^ 2 |
      MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ s ^ 2 / c ^ 2 * (Fintype.card ι + s ^ 2 *
        Δ (fun y ↦ Real.log (smoothedDensity μ₀ c s y)) (c • X ω + s • Z ω)) := by
  let Y := fun ω ↦ c • X ω + s • Z ω
  have hW : MemLp (fun ω ↦ X ω - P[X | MeasurableSpace.comap Y inferInstance] ω) 2 P := by
    refine (memLp_sub_denoiser hX hZ hXZ hc hs).ae_eq ?_
    filter_upwards [condExp_ae_eq_denoiser (c := c) hX hZ hXZ hXm hZm hs hXi] with ω hω
    rw [hω]
  have hWW := (hW.aestronglyMeasurable.integrable_rankOne_self_iff (𝕜 := ℝ)).2
    (hW.integrable_norm_pow two_ne_zero)
  have htr := (traceCLM ℝ (EuclideanSpace ℝ ι)).comp_condExp_comm
    (m := MeasurableSpace.comap Y inferInstance) hWW
  simp only [Function.comp_def, traceCLM_apply, trace_rankOne, real_inner_self_eq_norm_sq] at htr
  refine htr.symm.trans ?_
  filter_upwards [tweedie_covariance hX hZ hXZ hXm hZm hc hs hXi] with ω hω
  rw [hω, laplacian_eq_trace_fderiv_gradient, ← funext (noisyScore_apply μ₀ c s)]
  simp [LinearMap.trace_one, finrank_euclideanSpace, mul_add]

end TauCeti.Probability
