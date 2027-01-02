/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat

/-!
# The Riemann curvature along a parallel vector field

Let `∇` be a metric connection without torsion on the tangent bundle of a Riemannian manifold, that
is, the Levi-Civita connection. If a vector field `T` is parallel near `x`, then `R(w, z) T = 0` at
`x`, and the symmetry `⟪R(T, v) w, z⟫ = ⟪R(w, z) T, v⟫` of the Riemann tensor gives

`R(T, v) = 0` for every tangent vector `v` at `x`

(`CovariantDerivative.IsMetricCompatible.curvatureTensor_eq_zero_of_cov_eq_zero_left`). So the
pairs `(T, v)` are flat directions of the connection, as the pairs `(∂ₛ, v)` on a Riemannian product
`S¹ × Y`.

## Main results

* `CovariantDerivative.IsMetricCompatible.curvatureTensor_eq_zero_of_cov_eq_zero_left`: the
  Riemann curvature `R(T, v)` vanishes for a parallel vector field `T`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 7
  (curvature symmetries).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **The Riemann curvature vanishes along a parallel vector field.** Let `∇` be a metric connection
without torsion on the tangent bundle of a Riemannian manifold. If the vector field `T` is of
class `C²` and parallel on an open neighbourhood of `x`, then `R(T, v) = 0` for every tangent
vector `v` at `x`. -/
theorem IsMetricCompatible.curvatureTensor_eq_zero_of_cov_eq_zero_left
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) {T : Π y : M, TangentSpace I y}
    (hT : CMDiff[U] 2 (T% T)) (hpar : ∀ y ∈ U, cov T y = 0) (v : TangentSpace I x) :
    cov.curvatureTensor x (T x) v = 0 := by
  ext w
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [hcov.inner_curvatureTensor_swap_pairs ht,
    cov.curvatureTensor_apply_eq_zero_of_cov_eq_zero hU hx hT hpar]
  simp

end CovariantDerivative
