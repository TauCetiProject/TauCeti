/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd.Gradient
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Gradients of slices on a product manifold

The squared gradient norm of the manifold slice of a C¹ function on
`ℝ × M` varies continuously in both the real parameter and the point.
-/

public noncomputable section

open Bundle Set
open scoped Bundle ContDiff Manifold TauCeti

namespace TauCeti.Manifold

variable {M : Type*} [TopologicalSpace M]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M]

/-- The squared norm of the gradient of a slice of a C¹ function on
`ℝ × M` is jointly continuous in the parameter and the point. -/
theorem continuous_norm_sq_mgradient_slice
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : ℝ × M → ℝ} (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u) :
    Continuous (fun p : ℝ × M ↦ ‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2) := by
  let d : ℝ × M → ℝ := fun p ↦ deriv (fun r ↦ u (r, p.2)) p.1
  have hd : Continuous d :=
    ContMDiff.continuous (n := 0) (fun p ↦ (hu p).deriv_uncurry (f := fun r x ↦ u (r, x))
      (n := 0) (by simp : (0 : ℕ∞ω) + 1 ≤ 1))
  let A : ℝ × M → ℝ := fun p ↦ ‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2
  let : IsContinuousRiemannianBundle ℝ (fun r : ℝ ↦ TangentSpace 𝓘(ℝ) r) :=
    instIsContinuousRiemannianBundle (riemannianMetricVectorSpace ℝ).toContinuousRiemannianMetric
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    instIsContinuousRiemannianBundleProd
  have hprod := isWarpedProduct_one (I := 𝓘(ℝ)) (J := I) (M := ℝ) (N := M)
  have hsum p := hprod.norm_sq_mgradient (hu.mdifferentiableAt one_ne_zero (x := p))
  have hrad (p : ℝ × M) :
      ‖mgradient 𝓘(ℝ) (fun r ↦ u (r, p.2)) p.1‖ ^ 2 = d p ^ 2 := by
    rw [norm_mgradient_eq_norm_gradient_of_eq rfl, gradient_eq_deriv', Real.norm_eq_abs, sq_abs]
  have heq : A = fun p ↦ ‖mgradient (𝓘(ℝ).prod I) u p‖ ^ 2 - d p ^ 2 := by
    funext p
    have h := hsum p
    rw [hrad] at h
    simp only [one_pow, inv_one, one_mul] at h
    exact eq_sub_of_add_eq' h.symm
  have hContinuous : Continuous A := heq.symm ▸ (continuous_norm_sq_mgradient hu).sub (hd.pow 2)
  exact hContinuous

end TauCeti.Manifold
