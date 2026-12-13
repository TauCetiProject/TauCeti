/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SubsetLipschitz
public import TauCeti.Geometry.Manifold.SmoothApprox.SphereExtension

/-!
# Lipschitz fillings of regular maps of spheres

A nullhomotopic `C^1` map from a Euclidean unit sphere into a Riemannian manifold
with its induced distance has a Lipschitz filling on the closed unit ball, with
the prescribed boundary parametrization. In dimension two these fillings give
spanning disks for the filling-area functional.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff Manifold NNReal

namespace ContinuousMap

variable {E F H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  [TopologicalSpace H] [EMetricSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ F H} [IsManifold J ∞ M] [BoundarylessManifold J M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]
  (f : C(sphere (0 : E) 1, M))

/-- For `m ≥ 1`, a nullhomotopic `C^m` map from the unit sphere has a global `C^m` extension
whose restriction to the closed unit ball is Lipschitz. -/
theorem exists_contMDiff_lipschitzOnWith_extension {m : ℕ∞} (hm : 1 ≤ m)
    (hf : ContMDiff (𝓡 n) J m f) (hnull : f.Nullhomotopic) :
    ∃ (g : E → M) (L : ℝ≥0), ContMDiff 𝓘(ℝ, E) J m g ∧
      LipschitzOnWith L g (closedBall 0 1) ∧ ∀ x : sphere (0 : E) 1, g x = f x := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨g, hg, hEq⟩ := (f.nullhomotopic_iff_exists_contMDiff_extension hf).1 hnull
  have hg₁ : ContMDiff 𝓘(ℝ, E) J 1 g := hg.of_le (WithTop.coe_le_coe.2 hm)
  obtain ⟨L, hL⟩ := hg₁.contMDiffOnSubset.exists_lipschitzWith_of_isCompact_isPreconnected
    (isCompact_closedBall (0 : E) 1) (convex_closedBall (0 : E) 1).isPreconnected
  exact ⟨g, L, hg, lipschitzOnWith_iff_restrict.2 hL, hEq⟩

/-- A `C^1` map from the unit sphere is nullhomotopic precisely when it admits a
Lipschitz filling of the closed unit ball with its given boundary parametrization. -/
theorem nullhomotopic_iff_exists_lipschitzWith_extension_closedBall (hf : ContMDiff (𝓡 n) J 1 f) :
    f.Nullhomotopic ↔ ∃ (g : closedBall (0 : E) 1 → M) (L : ℝ≥0),
      LipschitzWith L g ∧
        ∀ x : sphere (0 : E) 1, g ⟨x, sphere_subset_closedBall x.property⟩ = f x :=
  ⟨fun h ↦ by
    obtain ⟨g, L, -, hL, hEq⟩ := f.exists_contMDiff_lipschitzOnWith_extension le_rfl hf h
    exact ⟨_, L, hL.to_restrict, hEq⟩,
   fun ⟨g, _, hg, hEq⟩ ↦ f.nullhomotopic_iff_exists_extension_closedBall.2
     ⟨⟨g, hg.continuous⟩, hEq⟩⟩

end ContinuousMap
