/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Schwarzschild
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Schwarzschild.Plane
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Trapped.Basic
import TauCeti.Geometry.Manifold.Lorentzian.Model.Schwarzschild.Curvature
import TauCeti.Geometry.Manifold.Lorentzian.Null.Trapped.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.WarpedProd

/-!
# Spheres of symmetry of Schwarzschild-type spacetimes

Let `g = -Φ(r) dt² + Φ(r)⁻¹ dr²` be a Schwarzschild-type plane with `r > 0`, and let `(N, h)` be a
Riemannian manifold of positive dimension. In the warped product `g + r² h` consider the fibre over
`(t, r)`; for the unit sphere `N` it is a sphere of symmetry of radius `r`. Since
`g(grad r, grad r) = Φ(r)`, the fibre is untrapped exactly when `Φ(r) > 0`. Where `Φ(r) < 0`, the
gradient of `r` is timelike, and the fibre is trapped for the time orientation in which `grad r` is
future-directed, that is, in which `r` decreases along future-directed causal curves.

For `Φ = 1 - 2m/r` the first case is the Schwarzschild exterior `r > 2m`. There the null expansions
of the sphere of radius `r` are `θ(ℓ) = 2 dr(ℓ) / r`. The second case is `0 < r < 2m`.

## Main results

In the namespace `TauCeti.Manifold.IsSchwarzschildTypePlane`:

* `isUntrappedAt_warpedProdTangentSpace_prodMk_iff`: the fibre of radius `r` is untrapped exactly
  when `Φ(r) > 0`.
* `isTrappedAt_or_isTrappedAt_neg_warpedProdTangentSpace_prodMk_iff`: it is trapped for one of two
  opposite time orientations exactly when `Φ(r) < 0`.

In the namespace `TauCeti.Manifold`:

* `isSpacelikeCodimTwo_schwarzschildExteriorMetric_prodMk`: the spheres of symmetry of the
  Schwarzschild exterior are spacelike of codimension two.
* `normalExpansion_schwarzschildExteriorMetric_prodMk`: their expansion.
* `isUntrappedAt_schwarzschildExteriorMetric_prodMk`: they are untrapped.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 13 (the Schwarzschild plane).
-/

public section

noncomputable section

open Bundle Module TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open LorentzianMetric

variable {k : ℕ∞ω}

/-! ### Schwarzschild-type planes -/

namespace IsSchwarzschildTypePlane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {U : Opens ℝ} {Φ : ℝ → ℝ} {g : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × U) k}
  (hg : IsSchwarzschildTypePlane g.val Φ)
  (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) k (fun p : ℝ × U ↦ (p.2 : ℝ)))
  (hf₀ : ∀ p : ℝ × U, (p.2 : ℝ) ≠ 0)
  (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y))
  {cov : CovariantDerivative ((𝓘(ℝ).prod 𝓘(ℝ)).prod J) ((ℝ × ℝ) × F)
    (fun p : (ℝ × U) × N ↦ TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod J) p)}
  (hcov : (g.warpedProdTangentSpace _ hf hf₀ h).val.IsLeviCivitaConnection cov) (hk : k ≠ 0)
  (hF : finrank ℝ F ≠ 0) (x : ℝ × U) (y : N)
include hg hcov hk hF

/-- In the warped product `-Φ dt² + Φ⁻¹ dr² + r² h` the fibre over
`(t, r)` is untrapped, for any time orientation, exactly when `Φ(r) > 0`. -/
theorem isUntrappedAt_warpedProdTangentSpace_prodMk_iff
    (σ : (g.warpedProdTangentSpace _ hf hf₀ h).TimeOrientation) :
    σ.IsUntrappedAt J cov (fun z ↦ (x, z)) y ↔ 0 < Φ x.2 := by
  rw [TimeOrientation.isUntrappedAt_warpedProdTangentSpace_prodMk_iff hf hf₀ h x y
    (by simp) hcov hk σ hF, ← val_apply, hg.apply_gradient_radius_gradient_radius]

/-- In the warped product `-Φ dt² + Φ⁻¹ dr² + r² h` the fibre over `(t, r)` is trapped for one of
two opposite time orientations exactly when `Φ(r) < 0`. -/
theorem isTrappedAt_or_isTrappedAt_neg_warpedProdTangentSpace_prodMk_iff
    (σ : (g.warpedProdTangentSpace _ hf hf₀ h).TimeOrientation) :
    σ.IsTrappedAt J cov (fun z ↦ (x, z)) y ∨ (-σ).IsTrappedAt J cov (fun z ↦ (x, z)) y ↔
      Φ x.2 < 0 := by
  rw [TimeOrientation.isTrappedAt_or_isTrappedAt_neg_warpedProdTangentSpace_prodMk_iff hf hf₀ h x y
    (by simp) hcov hk σ hF, ← val_apply, hg.apply_gradient_radius_gradient_radius]

end IsSchwarzschildTypePlane

/-! ### The Schwarzschild exterior -/

section Exterior

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 2 + 1)] {m : ℝ} (hm : 0 ≤ m)

/-- The spheres of symmetry of the Schwarzschild exterior are spacelike immersions of codimension
two. -/
theorem isSpacelikeCodimTwo_schwarzschildExteriorMetric_prodMk (x : ℝ × schwarzschildRadii m) :
    (schwarzschildExteriorMetric V hm k).IsSpacelikeCodimTwo (𝓡 2)
      (fun z : Metric.sphere (0 : V) 1 ↦ (x, z)) := by
  rw [schwarzschildExteriorMetric_eq]
  exact isSpacelikeCodimTwo_warpedProdTangentSpace_prodMk _ _ _ _ x (by simp)

variable {cov : CovariantDerivative ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2))
    ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
    (fun p : (ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1 ↦
      TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) p)}
  (hcov : (schwarzschildExteriorMetric V hm k).val.IsLeviCivitaConnection cov) (hk : k ≠ 0)
  (x : ℝ × schwarzschildRadii m) (y : Metric.sphere (0 : V) 1)
include hcov hk

/-- **The expansion of the spheres of symmetry of the Schwarzschild exterior.** In the direction of
a normal vector `(u, 0)` the expansion of the sphere of radius `r` is `2 dr(u) / r`. -/
theorem normalExpansion_schwarzschildExteriorMetric_prodMk
    {n : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) (x, y)}
    (hn : (tangentSpaceProdEquiv (x, y) n).2 = 0) :
    (schwarzschildExteriorMetric V hm k).val.normalExpansion (𝓡 2) cov (fun z ↦ (x, z)) y n =
      2 * mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun p : ℝ × schwarzschildRadii m ↦ (p.2 : ℝ)) x
        (tangentSpaceProdEquiv (x, y) n).1 / x.2 := by
  rw [schwarzschildExteriorMetric_eq, val_warpedProdTangentSpace] at hcov
  rw [schwarzschildExteriorMetric_eq, val_warpedProdTangentSpace,
    ContMDiffNondegenerateMetric.normalExpansion_warpedProdTangentSpace_prodMk _ _ _ _ x y hcov hk
      hn, finrank_euclideanSpace_fin]
  push_cast
  ring

/-- The spheres of symmetry of the Schwarzschild exterior are untrapped, for any time
orientation. -/
theorem isUntrappedAt_schwarzschildExteriorMetric_prodMk
    (σ : (schwarzschildExteriorMetric V hm k).TimeOrientation) :
    σ.IsUntrappedAt (𝓡 2) cov (fun z ↦ (x, z)) y :=
  (IsSchwarzschildTypePlane.isUntrappedAt_warpedProdTangentSpace_prodMk_iff
    (isSchwarzschildTypePlane_schwarzschildBaseMetric hm)
    (contMDiff_subtypeVal.comp contMDiff_snd)
      (fun p ↦ (schwarzschildRadii_pos hm p.2).ne') (sphereRoundMetric.ofLE le_top) hcov hk
      (by simp) x y σ).2 (schwarzschildRadii_one_sub_div_pos hm x.2)

end Exterior

end TauCeti.Manifold
