/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Real

/-!
# Gradient energy on a Riemannian cone

For a profile on the real coordinate times a manifold, its restriction to
positive radii has gradient energy equal to the radial derivative squared
plus the link gradient energy divided by the radius squared.
-/

public noncomputable section

open Bundle TauCeti.Manifold TauCeti.Manifold.Cone
open scoped ContDiff Manifold TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}

/-- For the cone metric, the squared gradient decomposes into the squared
ordinary radial derivative and the inverse-square weighted link energy. -/
theorem norm_sq_mgradient_cone
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {f : ℝ × M → ℝ} {r : radiusDomain} {x : M}
    (hf : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) f ((r : ℝ), x)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle
        (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      ⟨(cone g).toRiemannianMetric⟩
    ‖mgradient (𝓘(ℝ).prod I) (fun p : radiusDomain × M ↦ f (p.1, p.2)) (r, x)‖ ^ 2 =
      deriv (fun s ↦ f (s, x)) (r : ℝ) ^ 2 +
        ((r : ℝ) ^ 2)⁻¹ * ‖mgradient I (fun y ↦ f (r, y)) x‖ ^ 2 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle
      (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    ⟨(cone g).toRiemannianMetric⟩
  have h_val : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) r :=
    mdifferentiableAt_comp_subtype_val_iff.mpr mdifferentiableAt_id
  have h_prod : MDifferentiableAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (fun p : radiusDomain × M ↦ ((p.1 : ℝ), p.2)) (r, x) :=
    (h_val.comp (r, x) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have h_slice : DifferentiableAt ℝ (fun s ↦ f (s, x)) (r : ℝ) :=
    (hf.comp (r : ℝ) (mdifferentiableAt_id.prodMk
      (mdifferentiableAt_const (c := x)))).differentiableAt
  have hf_restrict : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun p : radiusDomain × M ↦ f (p.1, p.2)) (r, x) := hf.comp (r, x) h_prod
  rw [g.isWarpedProduct_cone.norm_sq_mgradient hf_restrict]
  have h_radial := sq_norm_mgradient_restrictOpenTangentSpace_real_eq_sq_deriv radiusDomain h_slice
  dsimp only at h_radial
  have h_bundle := ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
    ).riemannianBundle_restrictOpenTangentSpace_eq radiusDomain
  rw [← h_bundle, toRiemannianMetric_ofLE] at h_radial
  exact congrArg (· + _) h_radial

end Bundle.ContMDiffRiemannianMetric
