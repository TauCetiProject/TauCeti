/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Sectional
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Strong

/-!
# Mixed sectional curvature of semi-Riemannian warped products

Let `g₁` and `g₂` be nondegenerate metrics of any signature on `M` and `N`, and `f : M → ℝ` a
nowhere vanishing function. The plane of the warped product `g₁ + f² g₂` spanned by a horizontal
vector `u`, tangent to the base, and a vertical vector `v`, tangent to the fibre, has sectional
curvature

`K(u, v) = -Hess f(u, u) / (f g₁(u, u))`, where `Hess f(u, u) = g₁(∇_u grad f, u)`.

It does not depend on `v`, nor on the metric `g₂` of the fibre.

## Main results

* `IsLeviCivitaConnection.sectionalCurvature_warpedProdTangentSpace_horizontal_vertical`, in the
  namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`: the formula above.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Proposition 42.
-/

public section

open CovariantDerivative Manifold
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] {k : ℕ∞ω}
  {g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k}
  {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) k f} {hf₀ : ∀ x, f x ≠ 0}
  {D₁ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} [ContMDiffCovariantDerivative D₁ 1]
  {cov : CovariantDerivative (I.prod J) (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)}
  [ContMDiffCovariantDerivative cov 1]

/-- **Mixed sectional curvature of a warped product** `g₁ + f² g₂`: for a horizontal vector `u` and
a vertical vector `v` that is not null, `K(u, v) = -g₁(D₁_u grad f, u) / (f g₁(u, u))`. For a null
vector `u` both sides are `0`. -/
theorem IsLeviCivitaConnection.sectionalCurvature_warpedProdTangentSpace_horizontal_vertical
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (hk : 2 ≤ k) (p : M × N) (u : TangentSpace I p.1)
    {v : TangentSpace J p.2} (hv : g₂ p.2 v v ≠ 0) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).sectionalCurvature cov p
      ((tangentSpaceProdEquiv p).symm (u, 0)) ((tangentSpaceProdEquiv p).symm (0, v)) =
        -g₁ p.1 (D₁ (g₁.gradient f) p.1 u) u / (f p.1 * g₁ p.1 u u) := by
  obtain ⟨D₂, _, h₂⟩ := g₂.exists_isLeviCivitaConnection (l := 1) (by simp)
    (one_add_one_eq_two.le.trans hk)
  have hp := hf₀ p.1
  rw [sectionalCurvature_apply]
  simp only [warpedProdTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_vertical
      h₁ h₂ hk, map_zero, map_smul, zero_apply, smul_apply, smul_eq_mul, mul_zero, add_zero,
    zero_add]
  rcases eq_or_ne (g₁ p.1 u u) 0 with hu | hu
  · simp [hu]
  · field_simp
    ring

end TauCeti.Manifold.ContMDiffNondegenerateMetric
