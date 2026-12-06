/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCoordinates
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# The Euclidean gradient in a coordinate frame

In the basis-adapted Euclidean coordinates of `TauCeti.Manifold.chartInvMap`, the components of
the Euclidean gradient are directional derivatives along the chart-local frame. The identity
holds for an arbitrary real function, using the totalized derivatives on both sides.

The chart computation is adapted from
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Module Riemannian.Tensor
open TauCeti.EuclideanSpace (coordEquiv coordEquiv_symm_single)
open scoped Gradient InnerProductSpace Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- In the basis-adapted coordinates `coordEquiv E ∘ extChartAt I p`, the Euclidean gradient of
`u ∘ chartInvMap p` has components equal to the derivatives of `u` along `chartLocalFrame`. -/
theorem gradient_comp_chartInvMap_apply [I.Boundaryless] [IsManifold I 1 M] (p : M)
    {u : M → ℝ} {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (coordEquiv E).symm y ∈ (extChartAt I p).target)
    (k : Fin (finrank ℝ E)) :
    ∇ (fun z ↦ u (chartInvMap (I := I) p z)) y k =
      mvfderiv I u (chartInvMap (I := I) p y)
        (chartLocalFrame (I := I) p k (chartInvMap (I := I) p y)) := by
  have hx_src : chartInvMap (I := I) p y ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I), chartInvMap_apply]
    exact (extChartAt I p).map_target hy
  have hz_eq : extChartAt I p (chartInvMap (I := I) p y) = (coordEquiv E).symm y := by
    rw [chartInvMap_apply, (extChartAt I p).right_inv hy]
  have hcoord : ∇ (fun w ↦ u (chartInvMap (I := I) p w)) y k =
      ⟪∇ ((u ∘ (extChartAt I p).symm) ∘ (coordEquiv E).symm) y,
        EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    simp only [chartInvMap_apply, Function.comp_def]
  rw [hcoord, gradient, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coordEquiv_symm_single, ← hz_eq, chartLocalFrame_def,
    (Module.finBasis ℝ E).mvfderiv_localFrame_trivializationAt_eq_fderivWithin p
      hx_src u k, I.range_eq_univ, fderivWithin_univ]

end TauCeti.Manifold
