/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Gradients for warped products

The gradient of a function on a warped product is obtained from the
gradients of its two slices by inverse-square scaling in the second factor.
In particular, its squared length separates into the two slice energies.
-/

public section

open scoped Manifold
open Bundle

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {w : M → ℝ}

/-- In product tangent coordinates the gradient has horizontal component
the horizontal slice gradient and vertical component the vertical slice
gradient scaled by the inverse square of the warping function. -/
theorem IsWarpedProduct.tangentSpaceProdEquiv_mgradient
    (h : IsWarpedProduct I J N w) {f : M × N → ℝ} {p : M × N}
    (hf : MDifferentiableAt (I.prod J) 𝓘(ℝ) f p) :
    tangentSpaceProdEquiv p (mgradient (I.prod J) f p) =
      (mgradient I (fun x ↦ f (x, p.2)) p.1,
        (w p.1 ^ 2)⁻¹ • mgradient J (fun y ↦ f (p.1, y)) p.2) := by
  apply (tangentSpaceProdEquiv p).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, eq_comm, eq_mgradient_iff]
  intro v
  rw [h.inner_eq, ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_apply,
    real_inner_smul_left, inner_mgradient, inner_mgradient, hf.mvfderiv_prod_eq_add_apply]
  by_cases hw : w p.1 = 0
  · rw [h.eq_zero_of_warping_eq_zero hw v.2]
    simp only [map_zero, mul_zero, add_zero]
  · rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw), one_mul]

/-- The warped gradient energy is the sum of the horizontal slice energy
and the vertical slice energy multiplied by the inverse square of the
warping function. -/
theorem IsWarpedProduct.norm_sq_mgradient
    (h : IsWarpedProduct I J N w) {f : M × N → ℝ} {p : M × N}
    (hf : MDifferentiableAt (I.prod J) 𝓘(ℝ) f p) :
    ‖mgradient (I.prod J) f p‖ ^ 2 =
      ‖mgradient I (fun x ↦ f (x, p.2)) p.1‖ ^ 2 +
        (w p.1 ^ 2)⁻¹ * ‖mgradient J (fun y ↦ f (p.1, y)) p.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, h.inner_eq, h.tangentSpaceProdEquiv_mgradient hf]
  simp only [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (w p.1))), mul_pow]
  by_cases hw : w p.1 = 0
  · simp [hw]
  · field_simp

end TauCeti.Manifold
