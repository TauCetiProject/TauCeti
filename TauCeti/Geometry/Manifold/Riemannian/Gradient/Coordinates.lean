/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame.EuclideanGradient

/-!
# The gradient inner product in Euclidean chart coordinates

At a point of an extended chart target, the inverse Gram matrix of the coordinate frame gives
the inner product of two Riemannian gradients from the Euclidean gradients of the two coordinate
representatives. The formula requires only the metric on the tangent fibers.

The coordinate identity is adapted from
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle Module Riemannian.Tensor
open TauCeti.EuclideanSpace (coordEquiv)
open scoped Gradient InnerProductSpace Manifold Matrix

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pointwise identity between the Riemannian gradient inner product and the inverse chart Gram
bilinear form in coordinates. -/
theorem inner_mgradient_eq_matrixBilinearForm [I.Boundaryless] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) {u v : M → ℝ}
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (coordEquiv E).symm y ∈ (extChartAt I p).target) :
    ⟪mgradient I u (chartInvMap (I := I) p y),
        mgradient I v (chartInvMap (I := I) p y)⟫_ℝ =
      PDE.matrixBilinearForm
        (chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y))
        (∇ (fun z ↦ v (chartInvMap (I := I) p z)) y)
        (∇ (fun z ↦ u (chartInvMap (I := I) p z)) y) := by
  have hx_src : chartInvMap (I := I) p y ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I), chartInvMap_apply]
    exact (extChartAt I p).map_target hy
  rw [real_inner_comm, inner_mgradient, mgradient_def,
    rieszDual_eq_sum_chartLocalFrame (I := I) p hx_src, map_sum]
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, PDE.matrixBilinearForm_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, gradient_comp_chartInvMap_apply p hy i]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gradient_comp_chartInvMap_apply p hy j]

end TauCeti.Manifold
