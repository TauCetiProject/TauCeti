/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Restriction.NormedSpace

/-!
# Radial calculus on open subsets of the real line

For the restriction of the standard Euclidean metric to any open subset of `ℝ`,
the Laplace–Beltrami operator is the second derivative and the squared gradient
norm is the square of the first derivative. The first needs only pointwise regularity and the
second none.
These identities supply the radial terms in warped-product curvature formulas.
-/

public noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-- The Euclidean metric on an open subset of the real line multiplies its tangent coordinates. -/
theorem restrictOpenTangentSpace_real_inner {U : Opens ℝ} {n : ℕ∞ω}
    (s : U) (v w : TangentSpace 𝓘(ℝ) s) :
    (((riemannianMetricVectorSpace ℝ).ofLE (m := n) le_top).restrictOpenTangentSpace U).inner
      s v w = (show ℝ from v) * (show ℝ from w) := by
  rw [ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner, Real.inner_apply]
  simp only [Manifold.tangentSpaceOpenEquiv_apply]
  -- Both tangent models are the real line; forgetting the base point leaves the vector.
  rfl

/-- Squared tangent length on an open subset of the real line is the square of the coordinate. -/
theorem restrictOpenTangentSpace_real_inner_self {U : Opens ℝ} {n : ℕ∞ω}
    (s : U) (v : TangentSpace 𝓘(ℝ) s) :
    (((riemannianMetricVectorSpace ℝ).ofLE (m := n) le_top).restrictOpenTangentSpace U).inner
      s v v = (show ℝ from v) ^ 2 := by
  rw [restrictOpenTangentSpace_real_inner, pow_two]


/-- The Laplace–Beltrami operator of the restricted Euclidean metric on an open
subset of `ℝ` is the ordinary second derivative. -/
theorem laplaceBeltrami_restrictOpenTangentSpace_real_eq_deriv_deriv
    (U : Opens ℝ) {f : ℝ → ℝ} {x : U} (hf : ContDiffAt ℝ 2 f (x : ℝ)) :
    let g := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
    let : RiemannianBundle (fun r : U ↦ TangentSpace 𝓘(ℝ) r) :=
      ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
    laplaceBeltrami 𝓘(ℝ) (fun r : U ↦ f r) x = deriv (deriv f) x := by
  dsimp only
  rw [laplaceBeltrami_restrictOpenTangentSpace_eq_laplacian U hf,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  simp [iteratedDeriv_succ]

/-- The squared gradient norm for the restricted Euclidean metric on an open
subset of `ℝ` is the square of the ordinary derivative. -/
theorem sq_norm_mgradient_restrictOpenTangentSpace_real_eq_sq_deriv
    (U : Opens ℝ) (f : ℝ → ℝ) (x : U) :
    let g := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
    let : RiemannianBundle (fun r : U ↦ TangentSpace 𝓘(ℝ) r) :=
      ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
    ‖mgradient 𝓘(ℝ) (fun r : U ↦ f r) x‖ ^ 2 = deriv f x ^ 2 := by
  dsimp only
  rw [← ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
    ).riemannianBundle_restrictOpenTangentSpace_eq U,
    ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]
  refine (congrArg (· ^ 2) (norm_mgradient_comp_subtypeVal_eq_norm_fderiv U f x)).trans ?_
  rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs]

end TauCeti.Manifold
