/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Bochner
public import TauCeti.Probability.Distributions.Gaussian.Complexification.Embedding

/-!
# Real-sign UMD constants of Gaussian complexifications

At a matching finite exponent, the Gaussian embedding into a Bochner space and the real
inclusion give equality of the optimal real-sign cube constants. This allows multiplier
estimates on the complexification to use the UMD constant of the original real space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1 and 4.2.
-/

public section

open scoped ENNReal

namespace TauCeti.UMD

/-- Gaussian complexification at exponent `p` preserves the optimal UMD constant for
real signs at `p`, including when the constant is infinite. -/
@[simp]
theorem beta_gaussianComplexification {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    beta ℝ (GaussianComplexification p X) p = beta ℝ X p :=
  le_antisymm
    ((GaussianComplexification.toGaussianLpₗᵢ.beta_le p).trans (beta_bochner_le Fact.out))
    (GaussianComplexification.ofRealLI.beta_le p)

end TauCeti.UMD
