/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import TauCeti.Geometry.Symplectic.Weinstein.Basic
import TauCeti.Geometry.Manifold.Morse.Examples.Bowl
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Symplectic.Liouville.Ball
import TauCeti.Topology.Maps.Proper.Metric

/-!
# A symplectic vector space as a Weinstein manifold

Let `ω` be a linear symplectic form on a finite-dimensional real inner product space `E`. With the
radial primitive `λₓ(v) = ω(x, v) / 2`, whose Liouville field is `Z(x) = x / 2`, and the function
`‖x‖²`, the space `E` is a Weinstein manifold for its flat metric
(`TauCeti.SymplecticForm.isWeinstein_norm_sq`). Its one critical point is the origin. No
compatibility between `ω` and the inner product is needed.

The function is `‖x‖² = ⟪S x, x⟫ / 2` for `S = 2`, and `⟪S (x / 2), x⟫ = ‖x‖²`, so `S` is a Lyapunov
form of the field `x / 2`, which is therefore gradient-like for `‖x‖²`
(`LinearMap.IsSymmetric.exists_pos_forall_mul_le_mvfderiv_inner_apply_self_div_two`).

## References

* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012 (the standard Weinstein structure of `ℂⁿ`).
-/

public section

open Bundle Metric
open scoped Manifold

namespace TauCeti.SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A symplectic vector space is a Weinstein manifold.** For a linear symplectic form `ω` on a
finite-dimensional real inner product space, the constant form `ω`, its radial primitive
`λₓ(v) = ω(x, v) / 2`, the Liouville field `x / 2` and the function `‖x‖²` form a Weinstein manifold
for the flat metric. -/
theorem isWeinstein_norm_sq (ω : SymplecticForm E) :
    IsWeinstein ω.constSmooth ω.radialPrimitive (fun x : E ↦ (2⁻¹ : ℝ) • x)
      (fun x : E ↦ ‖x‖ ^ 2) where
  exists_isLiouvilleCompletion := ⟨closedBall 0 1, ω.isLiouvilleCompletion_closedBall one_pos⟩
  interior_eq := ω.constSmooth_interior_two_inv_smul
  isMorse := isMorse_norm_sq
  isProperMap := by simpa only [sub_zero] using isProperMap_norm_sq_sub (0 : E)
  bddBelow := ⟨0, Set.forall_mem_range.2 fun x ↦ sq_nonneg ‖x‖⟩
  finite_criticalPoints := by
    rw [criticalPoints_norm_sq]
    exact Set.finite_singleton 0
  gradientLike := by
    -- `‖x‖² = ⟪S x, x⟫ / 2` for `S = 2`, and `⟪S (x / 2), x⟫ = ‖x‖²`.
    let S : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E
    have hS : (S : E →ₗ[ℝ] E).IsSymmetric :=
      fun v w ↦ by simp [S, real_inner_smul_left, real_inner_smul_right]
    have hφ : (fun y : E ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ (S y) y / 2 :=
      funext fun y ↦ by simp [S, real_inner_smul_left]
    rw [hφ]
    exact hS.exists_pos_forall_mul_le_mvfderiv_inner_apply_self_div_two
      (A := (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E) one_pos (fun v ↦ by simp [S])
      (Z := fun x ↦ (2⁻¹ : ℝ) • x) fun x ↦ NormedSpace.fromTangentSpace_apply _ _

end TauCeti.SymplecticForm
