/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Mollification
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear

/-!
# Mollification does not increase the seminorms of `W^{k,∞}(Ω)`

Let `u ∈ W^{k,∞}(Ω)` and let `phi` be a smooth bump of radius `r`. At a point `x` whose closed ball
of radius `r` lies in `Ω`, the classical derivative of order `j ≤ k` of the mollification
`TauCeti.Wkp.smoothField phi (TauCeti.Wkp.value k u)` is a mean of the weak derivative `Dʲu`, so its
norm is at most the seminorm `|u|_{j,∞}`
(`TauCeti.Wkp.norm_iteratedFDeriv_smoothField_value_top_le`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.3.1, Theorem 1.
-/

public section

namespace TauCeti

namespace Wkp

open MeasureTheory Metric TopologicalSpace
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

/-- **Mollification does not increase the seminorms of `W^{k,∞}(Ω)`.** For `j ≤ k` and
`u ∈ W^{k,∞}(Ω)`, the derivative of order `j` of a mollification of `u` is bounded by the seminorm
`|u|_{j,∞}` at every point whose closed bump ball lies in `Ω`. -/
theorem norm_iteratedFDeriv_smoothField_value_top_le {j k : ℕ} (h : j ≤ k)
    (u : Wkp mu Omega ∞ k) (phi : ContDiffBump (0 : E)) {x : E}
    (hx : closedBall x phi.rOut ⊆ Omega) :
    ‖iteratedFDeriv ℝ j (smoothField phi (value k u)) x‖ ≤ seminorm k j h u := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, seminorm_zero_apply]
    exact norm_smoothField_top_le phi _ x
  | succ j =>
    rw [← norm_iteratedGradientChain, seminorm_succ_apply, ← value_toOrderL h]
    exact norm_iteratedGradientChain_smoothField_value_top_le j _ phi x hx

end Wkp

end TauCeti
