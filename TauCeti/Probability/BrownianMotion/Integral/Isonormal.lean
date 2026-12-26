/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Wiener
public import TauCeti.Probability.Malliavin.Isonormal

/-!
# The Wiener integral is an isonormal process

For a real Brownian motion `B` the Wiener integrals `∫₀ᵀ f dB` are jointly Gaussian and centred, and
`E[∫₀ᵀ f dB · ∫₀ᵀ g dB] = ∫₀ᵀ f g`. So they form an isonormal process on `L²(0, T)`
(`ProbabilityTheory.IsPreBrownianReal.isIsonormal_wienerIntegral`), and the general theory of
isonormal processes applies to them. For example, the Wick exponential of `f` is the density
`exp (∫₀ᵀ f dB - ½ ∫₀ᵀ f²)` of the Cameron–Martin theorem.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, §1.1.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The Wiener integrals over `(0, T]` form an isonormal process on `L²(0, T)`. -/
theorem isIsonormal_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    TauCeti.IsIsonormal (fun f : Lp ℝ 2 (timeMeasure T) ↦ ⇑(hB.wienerIntegral T f)) P where
  measurable f := (Lp.stronglyMeasurable _).measurable
  isGaussianProcess := hB.isGaussianProcess_wienerIntegral T
  integral_eq_zero := hB.integral_wienerIntegral T
  integral_mul f g := by
    rw [← (hB.wienerIntegral T).inner_map_map, L2.inner_def]
    simp [mul_comm]

end ProbabilityTheory.IsPreBrownianReal
