/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.MeasureTheory.Function.Lp.ClosureToLp

/-!
# The Banach space of continuous `W^{1,p}` functions on a bounded open set

Let `Ω` be an open subset with compact closure of a real normed space `E`, let `F` be a real Banach
space and `1 ≤ p ≤ ∞`. The space

`W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`

(`TauCeti.ContinuousW1p`) consists of the continuous functions `u` on the closure of `Ω` with a weak
derivative `Du ∈ Lᵖ(Ω)`. It is the weak-derivative graph space `TauCeti.WeakDerivStep` over the map
`ContinuousMap.closureToLp` from `C(closure Ω, F)` to `Lᵖ(Ω, F)`, so it is a Banach space for a norm
equivalent to the maximum of the sup norm of `u` and the `Lᵖ` norm of `Du`, for every `p` and
without regularity of the boundary of `Ω`. The function and the weak derivative of an element are
`TauCeti.WeakDerivStep.prev` and `TauCeti.WeakDerivStep.weakFDeriv`.

For `p` larger than the dimension of `E`, Morrey's theorem gives the elements of `W^{1,p}`
continuous representatives, on the closure of `Ω` if `Ω` has a bounded extension operator. This is
the range of exponents used for spaces of `W^{1,p}` maps between manifolds, where nonlinear changes
of coordinates in the target act on continuous maps. The comparison of the two norms is not proved
here.

## Main definitions

* `TauCeti.ContinuousW1p`: the space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`.

## Main results

* `TauCeti.ContinuousW1p.hasWeakFDerivOn`: the weak derivative of an element is a weak derivative of
  its continuous function.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **The Banach space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`**, for an open set `Ω` with compact
closure: the weak-derivative graph space over the map from the continuous functions on the closure
of `Ω` to `Lᵖ(Ω, F)`. Its elements are pairs of a continuous function on the closure of `Ω` and its
weak derivative in `Lᵖ(Ω)`. -/
abbrev ContinuousW1p (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (Ω : Opens E)
    [CompactSpace (closure (Ω : Set E))] (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :=
  WeakDerivStep (X := C(closure (Ω : Set E), F)) (F := F) μ Ω p (ContinuousMap.closureToLp μ p)

namespace ContinuousW1p

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
  [CompactSpace (closure (Ω : Set E))] {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The weak derivative of an element is a weak derivative of its continuous function. -/
theorem hasWeakFDerivOn (u : ContinuousW1p μ Ω p F) :
    HasWeakFDerivOn μ Ω (WeakDerivStep.prev _ u).zeroExtend (WeakDerivStep.weakFDeriv _ u) :=
  (WeakDerivStep.hasWeakFDerivOn_base_prev _ u).congr_ae (ContinuousMap.coeFn_closureToLp μ p _)

end ContinuousW1p

end TauCeti
