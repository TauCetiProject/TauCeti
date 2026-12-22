/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import TauCeti.Geometry.Symplectic.Weinstein.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Morse.Examples.Bowl
import TauCeti.Geometry.Symplectic.Liouville.Ball
import TauCeti.Topology.Maps.Proper.Metric

/-!
# A symplectic vector space as a Weinstein manifold

Let `ω` be a linear symplectic form on a finite-dimensional real inner product space `E`. With the
radial primitive `λₓ(v) = ω(x, v) / 2`, whose Liouville field is `Z(x) = x / 2`, and the function
`‖x‖²`, the space `E` is a Weinstein manifold for its flat metric
(`TauCeti.SymplecticForm.isWeinstein_norm_sq`). Its one critical point is the origin. No
compatibility between `ω` and the inner product is needed.

Here `dφ(Z) = ‖x‖²`, `|Z|² = ‖x‖² / 4` and `|dφ|² = 4 ‖x‖²`, so the gradient-like inequality holds
with the constant `4 / 17`.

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
    refine ⟨4 / 17, by norm_num, fun x ↦ ?_⟩
    -- `|Z| = ‖x‖ / 2` and `|dφ| ≤ 2 ‖x‖`, while `dφ(Z) = ‖x‖²`.
    let Z : TangentSpace 𝓘(ℝ, E) x := (2⁻¹ : ℝ) • x
    have hZ : ‖Z‖ = 2⁻¹ * ‖x‖ := by
      rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply]
      exact (norm_smul _ _).trans (by rw [Real.norm_of_nonneg (by positivity)])
    have hφ : ‖mvfderiv 𝓘(ℝ, E) (fun y : E ↦ ‖y‖ ^ 2) x‖ ≤ 2 * ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [mvfderiv_eq_fderiv_apply, norm_tangentSpace_vectorSpace]
      have hle := norm_fderiv_norm_sq_le (differentiableAt_id (𝕜 := ℝ) (x := x))
      rw [fderiv_id] at hle
      exact ContinuousLinearMap.le_of_opNorm_le _ (hle.trans
        (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le)) v
    calc 4 / 17 * (‖Z‖ ^ 2 + ‖mvfderiv 𝓘(ℝ, E) (fun y : E ↦ ‖y‖ ^ 2) x‖ ^ 2)
        ≤ 4 / 17 * ((2⁻¹ * ‖x‖) ^ 2 + (2 * ‖x‖) ^ 2) := by rw [hZ]; gcongr
      _ = ‖x‖ ^ 2 := by ring
      _ = 2 * inner ℝ x ((2⁻¹ : ℝ) • x) := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_inv_cancel_left₀ two_ne_zero]
      _ = _ := (mvfderiv_norm_sq_model_space_apply x Z).symm

end TauCeti.SymplecticForm
