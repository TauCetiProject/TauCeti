/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Harnack.Curvature
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic

/-!
# Volume bounds of earlier balls

For a family of flows with a common time gap, later scalar values control the earlier
balls at the queried times under eventual local curvature-operator nonnegativity,
scalar monotonicity, and Harnack comparison. When the later values tend to zero,
this control and parabolic noncollapse give a volume lower bound at every fixed
admissible radius. The manifolds and centers may vary in the family.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Section 41.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, T3Space (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, LindelofSpace (M i)]
  {g : ∀ i, ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M i → Type _)}
  {L : Filter ι} {a b r : ℝ}

/-- Given eventual local curvature-operator nonnegativity, scalar monotonicity and Harnack
comparison, vanishing later scalar values make the earlier parabolic cylinders eventually
pass the curvature test at a fixed admissible radius. Eventual parabolic noncollapse then
gives the intrinsic volume lower bound at that radius. -/
theorem eventually_mul_pow_le_riemannianVolume_eball_of_scalarCurvature_tendsto_zero
    (hab : a < b) (x : ∀ i, M i) (hr : 0 < r) {κ R : ℝ≥0∞} (hR : ENNReal.ofReal r ≤ R)
    {J : Set ℝ} (hJ : Ioc (a - r ^ 2) a ⊆ J)
    (hnoncollapse : ∀ᶠ i in L, IsKappaNoncollapsedOn (g i) J κ R)
    (hscalar : Tendsto (fun i ↦ (g i b).scalarCurvature (x i)) L (𝓝 0))
    (hpos : ∀ᶠ i in L, ∀ s ∈ Ioc (a - r ^ 2) a, ∀ y : M i,
      riemannianEDist I (toWithMetric (g i a) y) (toWithMetric (g i a) (x i)) < ENNReal.ofReal r →
      (g i s).HasNonnegativeCurvatureOperatorAt y)
    (hmono : ∀ᶠ i in L, ∀ s ∈ Ioc (a - r ^ 2) a, ∀ y : M i,
      riemannianEDist I (toWithMetric (g i a) y) (toWithMetric (g i a) (x i)) < ENNReal.ofReal r →
      (g i s).scalarCurvature y ≤ (g i a).scalarCurvature y)
    (hcompare : ∀ᶠ i in L, ∀ y : M i,
      let d := riemannianEDist I (toWithMetric (g i a) y) (toWithMetric (g i a) (x i))
      d < ENNReal.ofReal r →
        (g i a).scalarCurvature y ≤ (g i b).scalarCurvature (x i) *
          Real.exp (d.toReal ^ 2 / (2 * (b - a)))) :
    ∀ᶠ i in L,
      letI : EMetricSpace (WithMetric (g i a)) := .ofRiemannianMetric I _
      κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolume I _ (Metric.eball (toWithMetric (g i a) (x i)) (ENNReal.ofReal r)) := by
  have hsmall := eventually_riemannCurvatureNorm_lt_of_scalarCurvature_tendsto_zero
    (ε := r⁻¹ ^ 2) hab x (fun _ ↦ Ioc (a - r ^ 2) a) hscalar hpos hmono hcompare (by positivity)
  filter_upwards [hnoncollapse, hsmall] with i hκ hi
  exact (isKappaNoncollapsedOn_iff J κ R).mp hκ a (x i) r hr hR hJ
    ((parabolicCurvatureBound_iff a (x i) r).mpr (fun s hs y hy ↦ (hi s hs y hy).le))

end TauCeti.Manifold
