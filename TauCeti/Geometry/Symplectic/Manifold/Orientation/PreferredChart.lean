/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# The preferred charts of an almost complex manifold preserve the complex orientation

Let `X` be a manifold modelled on `E` with an almost complex structure `J`. The tangent space of `X`
at `x` is `E`, so `J x` is a complex structure on the vector space `E`, and the preferred chart at
`x` has the identity as its derivative at `x`. So a map `Φ : X → E` which agrees with the preferred
chart near `x`, such as the chart cut off by a bump function, is pseudoholomorphic at `x` from `J`
to the constant structure `J x`
(`TauCeti.isPseudoholomorphicAt_of_eventuallyEq_extChartAt`). If `Φ` is continuous, its local index
at `x`, for the complex orientation of `X` and the constant complex orientation of `E` given by
`J x`, is `1` (`TauCeti.localIndex_orientation_eq_one_of_eventuallyEq_extChartAt`).

## Main results

* `TauCeti.isPseudoholomorphicAt_of_eventuallyEq_extChartAt`: a map with the germ of the preferred
  chart at `x` is pseudoholomorphic at `x` for the constant structure `J x`.
* `TauCeti.localIndex_orientation_eq_one_of_eventuallyEq_extChartAt`: its local index at `x` is `1`
  for the complex orientations.
-/

public section

open Filter Module Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- A map `Φ : X → E` which near `x` is the preferred chart there is pseudoholomorphic at `x` for
the constant structure `J x` on `E`. -/
theorem isPseudoholomorphicAt_of_eventuallyEq_extChartAt {E H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {J : SmoothAlmostComplexStructure I X} {Φ : X → E} {x : X}
    (hΦ : Φ =ᶠ[𝓝 x] extChartAt I x) :
    IsPseudoholomorphicAt J
      (AlmostComplexStructure.constSmooth (V := E) (J.almostComplexStructureAt x)) Φ x := by
  refine isPseudoholomorphicAt_of_hasMFDerivAt
    ((hasMFDerivAt_extChartAt_self x).congr_of_eventuallyEq hΦ) fun w ↦ ?_
  -- Both sides are `J x w`, read in `E`.
  exact (J.almostComplexStructureAt_apply x w).symm.trans
    (AlmostComplexStructure.constSmooth_apply (V := E) _ (Φ x) w).symm

/-- A continuous map `Φ : X → E` which near `x` is the preferred chart there has local index `1` at
`x`, where `X` has the complex orientation and `E` that of the constant structure `J x`. -/
theorem localIndex_orientation_eq_one_of_eventuallyEq_extChartAt {E X : Type} {H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X] [T2Space X]
    [ChartedSpace H X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
    {n : ℕ} (hE : finrank ℝ E = n + 1) {Φ : C(X, E)} {x : X} (hΦ : Φ =ᶠ[𝓝 x] extChartAt I x) :
    ((J.orientation hE).toHomologicalOrientation hE).localIndex
      (((AlmostComplexStructure.constSmooth (V := E)
        (J.almostComplexStructureAt x)).orientation hE).toHomologicalOrientation hE) Φ x = 1 := by
  have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) Φ x) := by
    rw [((hasMFDerivAt_extChartAt_self x).congr_of_eventuallyEq hΦ).mfderiv]
    exact Function.injective_id
  have ho := J.isOrientationPreservingAt_orientation hE hE
    (isPseudoholomorphicAt_of_eventuallyEq_extChartAt (J := J) hΦ).mfderiv_apply_commute hinj
  exact (Manifold.Orientation.localIndex_toHomologicalOrientation hE hE _ _ Φ
    ho.isInvertible_mfderiv).trans
      (Manifold.Orientation.orientationSign_of_isOrientationPreservingAt ho)

end TauCeti
