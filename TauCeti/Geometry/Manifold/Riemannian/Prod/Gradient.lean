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
public import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Gradients on product manifolds

The squared gradient norm of the manifold slice of a C¹ function on
`ℝ × M` varies continuously in both the real parameter and the point.
For the product metric, the gradient of a sum `f(x) + g(y)` of functions
of the two factors is the product of their gradients.

## Main results

* `TauCeti.Manifold.continuous_norm_sq_mgradient_slice`: the squared gradient norm of the slices
  of a C¹ function on `ℝ × M` is jointly continuous.
* `TauCeti.Manifold.mgradient_comp_fst_add_comp_snd`: for the product metric,
  `grad (f(x) + g(y)) = (grad f (x), grad g (y))`.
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

section Sum

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- **The gradient of a sum of functions of the two factors** for the product metric is the
product of their gradients: `grad (f(x) + g(y)) = (grad f (x), grad g (y))`. -/
theorem mgradient_comp_fst_add_comp_snd {f : M → ℝ} {g : N → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) f) (hg : MDifferentiable J 𝓘(ℝ) g) :
    mgradient (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd) =
      prodVectorField (mgradient I f) (mgradient J g) := by
  funext p
  apply (tangentSpaceProdEquiv p).injective
  rw [isWarpedProduct_one.tangentSpaceProdEquiv_mgradient
    (((hf p.1).comp p mdifferentiableAt_fst).add ((hg p.2).comp p mdifferentiableAt_snd)),
    tangentSpaceProdEquiv_prodVectorField]
  -- The slices of the sum are `f` and `g` plus constants.
  have h₁ : (fun x ↦ (f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) (x, p.2)) =
      fun x ↦ f x + g p.2 := rfl
  have h₂ : (fun y ↦ (f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) (p.1, y)) =
      fun y ↦ g y + f p.1 :=
    funext fun _ ↦ add_comm _ _
  rw [h₁, h₂, mgradient_add_const, mgradient_add_const, one_pow, inv_one, one_smul]

end Sum

end TauCeti.Manifold
