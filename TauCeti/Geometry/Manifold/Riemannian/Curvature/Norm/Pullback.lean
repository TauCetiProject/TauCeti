/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Jet

/-!
# Convergence of full curvature norms under pullback

Convergence of pullback metric jets controls the full curvature norms of
the source metrics at the images of the moving evaluation points.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 5.11 and 5.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]

namespace TauCeti.Manifold

/-- Convergence of second pullback metric jets along local diffeomorphisms into
varying manifolds implies convergence of the full curvature norms at the image points.
The evaluation points are eventually interior to one chart of the common pullback domain. -/
theorem tendsto_riemannCurvatureNorm_of_tendsto_pullbackChartMetric
    {A ι : Type*} {l : Filter A} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {P : A → Type*} [∀ t, TopologicalSpace (P t)] [∀ t, T2Space (P t)]
    [∀ t, ChartedSpace H' (P t)] [∀ t, IsManifold J ∞ (P t)]
    (g : ∀ t, ContMDiffRiemannianMetric J ∞ F (TangentSpace J : P t → Type _))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f : ∀ t, M → P t) (hf : ∀ t, ContMDiff I J (∞ + 1) (f t))
    (hinv : ∀ t x, (mfderiv I J (f t) x).IsInvertible)
    {x : A → M} {a y : M} (hy : y ∈ (extChartAt I a).source)
    (hint : extChartAt I a y ∈ interior (range I))
    (hx : ∀ᶠ t in l, x t ∈ (extChartAt I a).source)
    (hxi : ∀ᶠ t in l, extChartAt I a (x t) ∈ interior (range I))
    (hjets :
      let m t := ((g t).pullback (f t) (hf t) fun z ↦ (hinv t z).injective).toNondegenerateMetric
      let G t := (m t).chartMetric a
      let G₀ := g₀.toNondegenerateMetric.chartMetric a
      let z t := extChartAt I a (x t)
      let z₀ := extChartAt I a y
      Tendsto (fun t ↦ LinearMap.toMatrix₂ b b (G t (z t)).toBilinForm) l
          (𝓝 (LinearMap.toMatrix₂ b b (G₀ z₀).toBilinForm)) ∧
        Tendsto (fun t k i j ↦ fderiv ℝ (fun w ↦ G t w (b i) (b j)) (z t) (b k)) l
          (𝓝 (fun k i j ↦ fderiv ℝ (fun w ↦ G₀ w (b i) (b j)) z₀ (b k))) ∧
        Tendsto (fun t m k i j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦
          G t w' (b i) (b j)) w (b k)) (z t) (b m)) l
          (𝓝 (fun m k i j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦
            G₀ w' (b i) (b j)) w (b k)) z₀ (b m)))) :
    Tendsto (fun t ↦ (g t).riemannCurvatureNorm (f t (x t))) l (𝓝 (g₀.riemannCurvatureNorm y)) := by
  let G t := (g t).pullback (f t) (hf t) fun z ↦ (hinv t z).injective
  have h := tendsto_riemannCurvatureNorm_of_tendsto_chartMetric b G g₀ hy hint hx hxi
    hjets.1 hjets.2.1 hjets.2.2
  exact h.congr fun t ↦ (g t).riemannCurvatureNorm_pullback_of_isInvertible (hf t) (hinv t) (x t)

end TauCeti.Manifold
