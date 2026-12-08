/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Discrete
import TauCeti.Topology.ContinuousMap.Bounded.AddContent

/-!
# Invariant means on infinite discrete groups

A left-invariant mean `m` on an infinite discrete group `G` gives the same value `c ≥ 0` to the
characteristic function of every point. The characteristic functions of `N` distinct points sum
to at most the constant function `1`, so `N c ≤ m 1 = 1` for every `N`, and hence `c = 0`.
Consequently `m` vanishes on every finitely supported function
(`TauCeti.Mean.IsLeftInvariant.apply_eq_zero_of_finite_support`, and
`TauCeti.AddMean.IsLeftInvariant.apply_eq_zero_of_finite_support` for additive groups). So an
invariant mean is a finitely additive probability on all subsets which is not countably additive:
the points of a countably infinite amenable group, for instance `ℤ`, have content `0` each and
content `1` together.

The counting argument is
`PositiveLinearMap.map_eq_zero_of_finite_support_of_indicator_singleton_eq`; left invariance
supplies its hypothesis that all points have the same value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1.
-/

public section

open Function
open scoped BoundedContinuousFunction

namespace TauCeti

namespace Mean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
  [Infinite G]

/-- On an infinite discrete group, a left-invariant mean vanishes on every finitely supported
function. -/
theorem IsLeftInvariant.apply_eq_zero_of_finite_support {m : Mean G} (hm : m.IsLeftInvariant)
    {f : UCB G} (hf : (support (f : G →ᵇ ℝ)).Finite) : m f = 0 := by
  have h := PositiveLinearMap.map_eq_zero_of_finite_support_of_indicator_singleton_eq
    (boundedContinuousFunctionEquiv G m).val 1
    (fun x => ?_) hf
  · rwa [boundedContinuousFunctionEquiv_apply, ← UCB.discreteAlgEquiv_apply,
      AlgEquiv.symm_apply_apply] at h
  -- The characteristic function of `{x}` is the left translate by `x` of that of `{1}`.
  rw [← (isLeftInvariant_iff_boundedContinuousFunction m).1 hm x
    (.indicator {1} (isClopen_discrete _)), BoundedContinuousFunction.indicator_compContinuous]
  congr 2
  ext y
  simp [eq_comm]

end Mean

namespace AddMean

variable {A : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DiscreteTopology A] [Infinite A]

/-- On an infinite discrete additive group, a left-invariant additive mean vanishes on every
finitely supported function. -/
theorem IsLeftInvariant.apply_eq_zero_of_finite_support {m : AddMean A}
    (hm : m.IsLeftInvariant) {f : AddUCB A} (hf : (support (f : A →ᵇ ℝ)).Finite) : m f = 0 := by
  have h := PositiveLinearMap.map_eq_zero_of_finite_support_of_indicator_singleton_eq
    (boundedContinuousFunctionEquiv A m).val 0
    (fun x => ?_) hf
  · rwa [boundedContinuousFunctionEquiv_apply, ← AddUCB.discreteAlgEquiv_apply,
      AlgEquiv.symm_apply_apply] at h
  -- The characteristic function of `{x}` is the left translate by `x` of that of `{0}`.
  rw [← (isLeftInvariant_iff_boundedContinuousFunction m).1 hm x
    (.indicator {0} (isClopen_discrete _)), BoundedContinuousFunction.indicator_compContinuous]
  congr 2
  ext y
  simp [eq_comm]

end AddMean

end TauCeti
