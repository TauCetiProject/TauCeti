/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Covering
public import TauCeti.Geometry.Manifold.Instances.UniversalCover

/-!
# Hyperbolic metrics on universal covers

A hyperbolic metric on a manifold pulls back along the universal-cover projection to a hyperbolic
metric on the universal cover, by the covering-pullback theorem
`TauCeti.HyperbolicMetric.exists_pullback_of_isCoveringMap`.

## Main result

* `TauCeti.HyperbolicMetric.UniversalCover.exists_hyperbolicMetric`: the universal cover of a
  hyperbolic manifold admits a hyperbolic metric given by the pullback of the base metric.
-/

public section

open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

namespace HyperbolicMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [T3Space X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [I.Boundaryless]
  [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]

omit [T3Space X] [PreconnectedSpace X] [IsManifold I ∞ X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] in
/-- The universal cover of a Hausdorff manifold is `T3`, since it is a locally compact Hausdorff
manifold. -/
theorem UniversalCover.t3Space (I : ModelWithCorners ℝ E H)
    [T3Space X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) : T3Space (UniversalCover x₀) := by
  have : LocallyCompactSpace (UniversalCover x₀) :=
    Manifold.locallyCompact_of_finiteDimensional (I := I) (M := UniversalCover x₀)
  infer_instance

/-- The universal cover of a hyperbolic manifold is hyperbolic, with the pullback metric along
the covering projection. -/
theorem UniversalCover.exists_hyperbolicMetric (g : HyperbolicMetric (I := I) (M := X)) (x₀ : X)
    [T3Space (UniversalCover x₀)] :
    Nonempty (HyperbolicMetric (I := I) (M := UniversalCover x₀)) := by
  refine exists_pullback_of_isCoveringMap (g := g)
    (f := (UniversalCover.proj (x₀ := x₀) : UniversalCover x₀ → X))
    (UniversalCover.contMDiff_proj (I := I) (n := ∞ + 1) x₀)
    (fun z => UniversalCover.isInvertible_mfderiv_proj (I := I) z)
    (UniversalCover.isCoveringMap x₀) ?_
  exact UniversalCover.proj_surjective_of_preconnectedSpace x₀

end HyperbolicMetric

end TauCeti

end

end
