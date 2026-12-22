/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Harnack.Curvature
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic

/-!
# Backward parabolic curvature bounds

A pointwise Harnack curvature bound gives the curvature test for parabolic noncollapse
when its upper bound is at most the inverse squared radius.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Section 41 and Appendix F.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- Under curvature-operator nonnegativity and scalar monotonicity on the earlier cylinder
and the earlier-to-later Harnack comparison, the cylinder satisfies the parabolic curvature
test if the later scalar cap gives a bound at most the inverse squared radius. -/
theorem parabolicCurvatureBound_of_later_scalarCurvature_le
    {a b r C : ℝ} (hab : a < b) (x : M) (hscalar : (g b).scalarCurvature x ≤ C)
    (hpos : ∀ s ∈ Ioc (a - r ^ 2) a, ∀ y : M,
      riemannianEDist I (toWithMetric (g a) y) (toWithMetric (g a) x) < ENNReal.ofReal r →
      (g s).HasNonnegativeCurvatureOperatorAt y)
    (hmono : ∀ s ∈ Ioc (a - r ^ 2) a, ∀ y : M,
      riemannianEDist I (toWithMetric (g a) y) (toWithMetric (g a) x) < ENNReal.ofReal r →
      (g s).scalarCurvature y ≤ (g a).scalarCurvature y)
    (hcompare : ∀ y : M,
      let d := riemannianEDist I (toWithMetric (g a) y) (toWithMetric (g a) x)
      d < ENNReal.ofReal r →
        (g a).scalarCurvature y ≤ (g b).scalarCurvature x *
          Real.exp (d.toReal ^ 2 / (2 * (b - a))))
    (hscale : max C 0 * Real.exp (r ^ 2 / (2 * (b - a))) ≤ r⁻¹ ^ 2) :
    ParabolicCurvatureBound g a x r := by
  rw [parabolicCurvatureBound_iff]
  intro s hs y hy
  exact (riemannCurvatureNorm_le_of_later_scalarCurvature_le hab x s y hy hscalar
    (hpos s hs y hy) (hmono s hs y hy) (hcompare y hy)).trans hscale

end TauCeti.Manifold
