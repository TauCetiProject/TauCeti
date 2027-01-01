/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.FiniteRepresentability

/-!
# Finite representability and the norm of a first-order projection

Let `a i ∈ Lᵖ(μ)` be scalar coordinates with biorthogonal tests `b i`, `1 ≤ p < ∞`, and let `t` be a
finite set of indices. The projection `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) • f` of `Lᵖ(μ; E)` is the
truncation `TauCeti.BiorthogonalAt.truncation`. If `E` is finitely representable in `F`, its norm
for `E` is at most its norm for `F` (`TauCeti.FinitelyRepresentable.enorm_truncation_le`). So a
bound for these projections is a local property of the Banach space: it depends only on the
finite-dimensional subspaces. The coordinates need not be independent.

This is the biorthogonal case of
`TauCeti.FinitelyRepresentable.enorm_finiteCoordinateOperator_le` for general coordinates and tests.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–98, and §7.4, pp. 109–115.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω ι 𝕜 E F : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜}

/-- **Projection norms are local.** If `E` is finitely representable in `F` and `1 ≤ p < ∞`, the
projection of `Lᵖ(μ; E)` onto the coefficient sums with indices in `t` has at most the norm of the
projection of `Lᵖ(μ; F)` for the same coordinates and tests. -/
theorem FinitelyRepresentable.enorm_truncation_le (hEF : FinitelyRepresentable 𝕜 E F)
    (h : BiorthogonalAt a b p μ) (hp : p ≠ ∞) (t : Finset ι) :
    ‖h.truncation E t‖ₑ ≤ ‖h.truncation F t‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, h.norm_truncation, h.norm_truncation,
    ofReal_norm, ofReal_norm]
  exact hEF.enorm_finiteCoordinateOperator_le _ _ hp

end TauCeti
