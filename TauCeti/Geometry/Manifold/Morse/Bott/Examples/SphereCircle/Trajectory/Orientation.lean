/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.KleinBottle.Orientation
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Trajectory.Space

/-!
# The space of trajectories from `(N, π)` to `(S, π)` is not orientable

Let `E` be a three-dimensional real inner product space with unit sphere `S²`, `u` a unit vector,
`v ≠ 0` a vector orthogonal to `u`, `ρ` the reflection across `v^⊥` and `ε > 0`. The mapping torus
`X` of `τ (p, w) = (ρ p, conj w)` on `S² × S¹` carries the Morse–Bott function
`f [t, p, w] = ⟪p, u⟫ + ε Re w` (`TauCeti.sphereCircleTorusHeight`), with critical circles
`C = {[t, u, -1]}` and `D = {[t, -u, -1]}` of Morse indices `2` and `0`. For the metric `dt² + g`
descended from the product of the round metrics, the space `𝓜(C, D)` of negative gradient
trajectories from `C` to `D` up to time translation is homeomorphic to the Klein bottle
(`TauCeti.sphereCircleTrajectoryHomeomorph`).

So `𝓜(C, D)` is not orientable: whatever charts it is given, modelled on a two-dimensional real
normed space, it has no homological orientation
(`TauCeti.isEmpty_homologicalOrientation_sphereCircleTrajectory`), and whatever boundaryless
smooth structure it is given, it has no smooth orientation
(`TauCeti.not_orientable_sphereCircleTrajectory`). These statements fix no manifold structure on
`𝓜(C, D)`, so they apply to any structure it may be given, for instance from Morse–Bott charts
adapted to the gradient. The four-manifold `X`, on the other hand, is orientable
(`TauCeti.orientable_smoothMappingTorus_sphereCircleReflection`). The non-orientability of
`𝓜(C, D)` reflects that of the negative normal plane bundle of `C`, whose orientation line has
monodromy `-1` around `C`
(`TauCeti.isEmpty_vectorBundleOrientation_negativeNormalSpace_sphereCircleCriticalCircle`).

The identification of `𝓜(C, D)` with the Klein bottle uses a linear isometry `j : ℂ → u^⊥` with
`ρ ∘ j = j ∘ conj`, which exists because `v ≠ 0`
(`TauCeti.exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero`).

## Main results

* `TauCeti.nonempty_sphereCircleTrajectory_homeomorph`: `𝓜(C, D)` is homeomorphic to the Klein
  bottle.
* `TauCeti.t2Space_sphereCircleTrajectory`: `𝓜(C, D)` is Hausdorff.
* `TauCeti.isEmpty_homologicalOrientation_sphereCircleTrajectory`: `𝓜(C, D)` has no homological
  orientation for any charts.
* `TauCeti.not_orientable_sphereCircleTrajectory`: `𝓜(C, D)` is not orientable for any smooth
  structure.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (orientations of Morse–Bott trajectory spaces).
-/

public section

open Bundle Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

open _root_.TauCeti.Manifold

attribute [local instance] finrank_real_complex_fact'

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2 + 1)]

/-- A space of dimension `2 + 1` is finite-dimensional, so its unit sphere is compact. -/
local instance instFiniteDimensionalSphereCircleTrajectoryOrientation : FiniteDimensional ℝ E :=
  .of_fact_finrank_eq_succ 2

variable {v : E} {u : sphere (0 : E) 1} {ε : ℝ}
  [RiemannianBundle (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦
    TangentSpace (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) z)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) 1
    (ℝ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
    (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦
      TangentSpace (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) z)]
  (hY : IsLocalRiemannianIsometry (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1)))
    (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) (Function.uncurry
      (SmoothMappingTorus.mk (sphereCircleReflection v))))

include hY

/-- **The space of trajectories from `(N, π)` to `(S, π)` is a Klein bottle.** For `v ≠ 0`,
`⟪v, u⟫ = 0` and `ε > 0`, the quotient `𝓜(C, D)` of the set of points on negative gradient
trajectories of `f [t, p, w] = ⟪p, u⟫ + ε Re w` from `C = {[t, u, -1]}` to `D = {[t, -u, -1]}` by
time translation is homeomorphic to the Klein bottle. -/
theorem nonempty_sphereCircleTrajectory_homeomorph (hv : v ≠ 0) (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0) :
    Nonempty (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε)) ≃ₜ KleinBottle) :=
  have ⟨j, hj, hju⟩ := exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero hv huv
  ⟨sphereCircleTrajectoryHomeomorph hY j hj hε huv hju⟩

/-- The space `𝓜(C, D)` of trajectories from `(N, π)` to `(S, π)` is Hausdorff, being homeomorphic
to the Klein bottle. -/
theorem t2Space_sphereCircleTrajectory (hv : v ≠ 0) (hε : 0 < ε) (huv : ⟪v, (u : E)⟫ = 0) :
    T2Space (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε))) :=
  have ⟨e⟩ := nonempty_sphereCircleTrajectory_homeomorph hY hv hε huv
  e.isEmbedding.t2Space

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The space of trajectories from `(N, π)` to `(S, π)` has no homological orientation.** For
`v ≠ 0`, `⟪v, u⟫ = 0` and `ε > 0`, whatever charts the space `𝓜(C, D)` of negative gradient
trajectories of `f [t, p, w] = ⟪p, u⟫ + ε Re w` from `C = {[t, u, -1]}` to `D = {[t, -u, -1]}` is
given, modelled on a two-dimensional real normed space, it has no homological orientation, since it
is homeomorphic to the Klein bottle. The space is Hausdorff
(`TauCeti.t2Space_sphereCircleTrajectory`), so the hypothesis `T2Space` always holds. -/
theorem isEmpty_homologicalOrientation_sphereCircleTrajectory (hv : v ≠ 0) (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0)
    [T2Space (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε)))]
    [ChartedSpace F (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε)))] (hF : finrank ℝ F = 2) :
    IsEmpty (HomologicalOrientation (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε))) F 2) :=
  have ⟨e⟩ := nonempty_sphereCircleTrajectory_homeomorph hY hv hε huv
  KleinBottle.isEmpty_homologicalOrientation_of_homeomorph hF e

/-- **The space of trajectories from `(N, π)` to `(S, π)` is not orientable**, although the
mapping torus `X` is (`TauCeti.orientable_smoothMappingTorus_sphereCircleReflection`). For
`v ≠ 0`, `⟪v, u⟫ = 0` and `ε > 0`, whatever `C¹` structure the space `𝓜(C, D)` of negative
gradient trajectories of `f [t, p, w] = ⟪p, u⟫ + ε Re w` from `C = {[t, u, -1]}` to
`D = {[t, -u, -1]}` is given, modelled on a boundaryless model with corners on a two-dimensional
real normed space, it has no smooth orientation. -/
theorem not_orientable_sphereCircleTrajectory (hv : v ≠ 0) (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0) {I : ModelWithCorners ℝ F F} [I.Boundaryless]
    [T2Space (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε)))]
    [ChartedSpace F (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε)))]
    [IsManifold I 1 (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε)))] (hF : finrank ℝ F = 2) :
    ¬ Orientable I (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε))) :=
  have ⟨e⟩ := nonempty_sphereCircleTrajectory_homeomorph hY hv hε huv
  KleinBottle.not_orientable_of_homeomorph hF e

end TauCeti
