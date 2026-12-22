/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Symmetric.TwoDimensional
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormSq
import Mathlib.Tactic.Ring

/-!
# The Hessian identity on a Riemannian surface

For a twice continuously differentiable real function on a Riemannian surface, write
`q = |grad f|²`. Where `q > 0`, the Hilbert–Schmidt squared norm of the native scalar Hessian
satisfies

`2 |Hess f|² = |grad q|² / q - 2 ⟪grad q, grad f⟫ Δf / q + 2 (Δf)²`.

The Hilbert–Schmidt squared norm is written as the double sum of squared Hessian components
in an arbitrary orthonormal basis of the two-dimensional tangent space. This is the same
convention as the native Bochner formula. The denominator-cleared identity holds at every
point, including critical points of `f`.

Only a `C¹` metric and a function that is `C²` at the point are required. The algebra applies
to the actual Levi–Civita derivative of the Riemannian gradient.

## References

* S. Lynch, *The Cheng–Yau gradient estimate for Jacobi fields*, preprint (2026), §4,
  arXiv:2611.12758v1.
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x : M}

/-- The denominator-cleared two-dimensional Hessian identity, in any orthonormal basis of
the native tangent space. It also holds at critical points. -/
theorem two_mul_sum_hessian_sq_mul_norm_sq_mgradient
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    2 * (∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2) * ‖mgradient I f x‖ ^ 2 =
      ‖mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x‖ ^ 2 -
        2 * ⟪mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x, mgradient I f x⟫_ℝ *
          laplaceBeltrami I f x +
        2 * (laplaceBeltrami I f x) ^ 2 * ‖mgradient I f x‖ ^ 2 := by
  let A := (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x).toLinearMap
  have hH (v w : TangentSpace I x) : ⟪A v, w⟫_ℝ = hessian I f x v w :=
    (ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient I f x v w).symm
  have hA : A.IsSymmetric := by
    intro v w
    rw [hH, real_inner_comm (A w) v, hH]
    exact hessian_symm x hf v w
  have htrace : LinearMap.trace ℝ (TangentSpace I x) A = laplaceBeltrami I f x := by
    rw [laplaceBeltrami_def, divergence_def]
  have hsum : (∑ i, ∑ j, ⟪A (b i), b j⟫_ℝ ^ 2) =
      ∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2 := by simp_rw [hH]
  have halg := hA.sum_sq_inner_apply_mul_norm_sq_eq b (mgradient I f x)
  rw [hsum, htrace] at halg
  have hgrad : mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x =
      (2 : ℝ) • A (mgradient I f x) := mgradient_norm_sq_mgradient hf
  have hnorm : ‖mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x‖ ^ 2 =
      4 * ‖A (mgradient I f x)‖ ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow]
    norm_num
  have hinner : ⟪mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x,
      mgradient I f x⟫_ℝ = 2 * ⟪A (mgradient I f x), mgradient I f x⟫_ℝ := by
    rw [hgrad, real_inner_smul_left]
  rw [hnorm, hinner]
  convert congrArg (fun r : ℝ ↦ 2 * r) halg using 1 <;> ring

/-- Where `q = |grad f|²` is positive, the squared Hilbert–Schmidt norm of the Hessian is
expressed using `grad q`, `grad f`, and the native Laplacian. -/
theorem two_mul_sum_hessian_sq_eq_of_norm_sq_mgradient_pos
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hq : 0 < ‖mgradient I f x‖ ^ 2) :
    2 * (∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2) =
      ‖mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x‖ ^ 2 / ‖mgradient I f x‖ ^ 2 -
        2 * ⟪mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x, mgradient I f x⟫_ℝ *
          laplaceBeltrami I f x / ‖mgradient I f x‖ ^ 2 +
        2 * (laplaceBeltrami I f x) ^ 2 := by
  have h := congrArg (fun r : ℝ ↦ r / ‖mgradient I f x‖ ^ 2)
    (two_mul_sum_hessian_sq_mul_norm_sq_mgradient hf b)
  simpa only [add_div, sub_div, mul_div_cancel_right₀ _ hq.ne'] using h

end TauCeti.Manifold
