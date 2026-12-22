/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Free
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Calculus.FDeriv.Det.NormalizeDet

/-!
# Paths normalized to determinant one as Dyson series

On an `n`-dimensional real inner product space, a path `Γ` of positive determinant is rescaled to
determinant one by `(det Γ)^(-1/n)` (`ContinuousLinearMap.normalizeDet`), and the normalized path
`G` solves the linear equation `G' = Y G` for the trace-free part `Y` of the logarithmic derivative
`Γ' Γ⁻¹` (`HasDerivAt.normalizeDet`). So when `Γ` starts at `1`, the normalized path is the left
Dyson series of `Y`: every differentiable path of positive determinant from `1` whose trace-free
logarithmic derivative is continuous is, up to a positive scalar factor, the propagator of a
trace-free linear equation.

## Main results

* `TauCeti.dysonSeriesLeft_traceFreePart`: the normalization of a path from `1` is the left Dyson
  series of the trace-free part of its logarithmic derivative.
-/

public section

open ContinuousLinearMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normalization of a path `Γ` from `1` of positive determinant is the left Dyson series of
the trace-free part of its logarithmic derivative `Γ' Γ⁻¹`. -/
theorem dysonSeriesLeft_traceFreePart {Γ Γ' : ℝ → E →L[ℝ] E}
    (hΓ : ∀ t, HasDerivAt Γ (Γ' t) t) (hpos : ∀ t, 0 < (Γ t).det)
    (hc : Continuous fun t ↦ traceFreePart ℝ E (Γ' t ∘L (Γ t).inverse)) (h₀ : Γ 0 = 1) (t : ℝ) :
    dysonSeriesLeft (fun t ↦ traceFreePart ℝ E (Γ' t ∘L (Γ t).inverse)) t =
      normalizeDet (Γ t) := by
  rw [eq_dysonSeriesLeft_mul hc (fun u ↦ (hΓ u).normalizeDet (hpos u)) t, h₀,
    normalizeDet_of_det_eq_one (by rw [ContinuousLinearMap.one_def, det_id]), mul_one]

end TauCeti
