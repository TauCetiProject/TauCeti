/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature on a vector field with scalar covariant derivative

Let `∇` be a smooth torsion-free connection on the tangent bundle and `Z` a smooth vector field with
`∇_v Z = a v` for every tangent vector `v`, where `a` is a function. The Ricci identity gives

`R(u, v) Z = da(u) v - da(v) u`.

No metric is involved. For the Levi-Civita connection of a metric `g` and `Z = grad f` the
hypothesis says that the Hessian of `f` is `a g`; the Riemannian case in this form is
`TauCeti.Manifold.curvatureTensor_mgradient_of_hessian_eq_mul_inner`. The proofs are generalized
from `TauCeti.Geometry.Manifold.Riemannian.Hessian.PureTrace`, which now deduces the Riemannian
statements from this file.

## Main results

* `CovariantDerivative.secondCovariantDerivative_apply_of_cov_eq_smul`: `∇²_{u, v} Z = da(u) v`.
* `CovariantDerivative.curvatureTensor_apply_of_cov_eq_smul`: the formula above.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- If `∇` and `Z` are smooth and `∇_v Z = a v` for all tangent vectors `v`, then the second
covariant derivative of `Z` is `∇²_{u, v} Z = da(u) v`. -/
theorem secondCovariantDerivative_apply_of_cov_eq_smul
    {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z)) {a : M → ℝ}
    (h : ∀ x (v : TangentSpace I x), cov Z x v = a x • v) {x : M} (ha : MDiffAt a x)
    (u v : TangentSpace I x) :
    cov.secondCovariantDerivative cov Z x u v = mvfderiv I a x u • v := by
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have heq : (fun y ↦ cov Z y (V y)) = a • V := funext fun y ↦ h y (V y)
  rw [cov.secondCovariantDerivative_apply cov hZ x hV, heq,
    cov.isCovariantDerivativeOnUniv.leibniz (hV.mdifferentiableAt (by simp)) ha, h x]
  simp

/-- **Curvature on a vector field with scalar covariant derivative**: if `∇` is smooth and torsion
free, and `∇_v Z = a v` for all tangent vectors `v`, then `R(u, v) Z = da(u) v - da(v) u`. -/
theorem curvatureTensor_apply_of_cov_eq_smul (ht : cov.IsTorsionFree)
    {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z)) {a : M → ℝ}
    (h : ∀ x (v : TangentSpace I x), cov Z x v = a x • v) {x : M} (ha : MDiffAt a x)
    (u v : TangentSpace I x) :
    cov.curvatureTensor x u v (Z x) = mvfderiv I a x u • v - mvfderiv I a x v • u := by
  rw [← cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hZ x u v,
    cov.secondCovariantDerivative_apply_of_cov_eq_smul hZ h ha,
    cov.secondCovariantDerivative_apply_of_cov_eq_smul hZ h ha]

end CovariantDerivative
