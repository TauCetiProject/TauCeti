/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.MetricComparison

/-!
# Filling area under a change of metric

A quadratic bound between target metrics compares the parametric areas of every
Lipschitz filling. In dimension two the same factor bounds their infima for a fixed
extended distance on the target.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Manifold MeasureTheory Metric Module TauCeti
open scoped ContDiff ENNReal Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {n m : ℕ∞ω}

/-- A quadratic bound between target metrics gives the same bound on the filling area of a loop
in a two-dimensional inner product space. Both filling classes use the fixed target distance. -/
theorem fillingArea_le_of_inner_le
    (g₀ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g₁ : ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _)) {c : ℝ} (hc : 0 < c)
    (hF : finrank ℝ F = 2) (h : ∀ x v, g₁.inner x v v ≤ c * g₀.inner x v v)
    (γ : sphere (0 : F) 1 → M) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
     fillingArea I γ) ≤ ENNReal.ofReal c *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.toRiemannianMetric⟩
       fillingArea I γ) := by
  have hc₀ := (ENNReal.ofReal_pos.2 hc).ne'
  simp only [fillingArea_def, ENNReal.mul_iInf_of_ne hc₀ ENNReal.ofReal_ne_top]
  refine iInf_mono fun f ↦ iInf_mono fun _ ↦ ?_
  simpa only [hF, Real.sq_sqrt hc.le] using
    g₀.parametricAreaOn_le_of_inner_le g₁ f (measurableSet_closedBall : MeasurableSet
      (closedBall (0 : F) 1)) hc.le fun x _ v ↦ h (f x) v

end Bundle.ContMDiffRiemannianMetric
