/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Curvature.Selection.Basic

/-!
# Expanding curvature-controlled regions in normalized ancient families

A sequence of search balls whose radii grow without bound in their initial
curvature scales admits a single sequence of selected centers and rescalings.
Each rescaling has scalar curvature one at its center. Every fixed radius is
eventually contained in the expanding controlled regions. The selected metrics
retain the original noncollapse constant, which gives a uniform lower bound
for their terminal volumes at the small radii tested by the curvature bound.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 9.62
  and Lemma 9.65.
* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} {M : A → Type*}
  [∀ a, TopologicalSpace (M a)] [∀ a, ChartedSpace H (M a)] [∀ a, IsManifold I ∞ (M a)]
  [∀ a, T3Space (M a)] [∀ a, PreconnectedSpace (M a)] [∀ a, LindelofSpace (M a)]

/-- Families indexed by a filter admit expanding normalized regions with full curvature norm
at most four when the initial radius-curvature product tends to infinity. The same choices
apply at every radius, and noncollapse bounds the terminal volume when the inverse square
of the radius is at least four. Scalar-curvature comparison is needed on the search balls. -/
theorem exists_parabolicRescale_tendsto_radius_atTop
    {l : Filter A} (g : ∀ a, ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M a → Type _))
    (b r : A → ℝ) (x : ∀ a, M a) (κ : ℝ≥0∞)
    (hr : ∀ a, 0 < r a) (hx : ∀ a, 0 < (g a (b a)).scalarCurvature (x a))
    (hcompact : ∀ a,
      letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g a (b a)))
      IsCompact (Metric.closedBall (toWithMetric (g a (b a)) (x a)) (r a)))
    (hscale : Tendsto (fun a ↦ r a * Real.sqrt ((g a (b a)).scalarCurvature (x a)) / 2) l atTop)
    (hg : ∀ a, IsKappaNoncollapsedOn (g a) (Iic (b a)) κ ∞)
    (hpos : ∀ a s, s ≤ b a → ∀ y : M a,
      riemannianEDist I (toWithMetric (g a (b a)) y) (toWithMetric (g a (b a)) (x a)) <
        ENNReal.ofReal (r a) → (g a s).HasNonnegativeCurvatureOperatorAt y)
    (hmono : ∀ a s, s ≤ b a → ∀ y : M a,
      riemannianEDist I (toWithMetric (g a (b a)) y) (toWithMetric (g a (b a)) (x a)) <
        ENNReal.ofReal (r a) → (g a s).scalarCurvature y ≤ (g a (b a)).scalarCurvature y) :
    ∃ (q : ∀ a, M a) (Q L : A → ℝ) (hQ : ∀ a, 0 < Q a),
      let G (a : A) := parabolicRescale (g a) (b a) (hQ a)
      Tendsto L l atTop ∧
      ∀ a, riemannianEDist I (toWithMetric (g a (b a)) (q a)) (toWithMetric (g a (b a)) (x a)) <
          ENNReal.ofReal (r a) ∧
        Q a = (g a (b a)).scalarCurvature (q a) ∧ (G a 0).scalarCurvature (q a) = 1 ∧
        (∀ s ≤ 0, ∀ y : M a,
          riemannianEDist I (toWithMetric (G a 0) y) (toWithMetric (G a 0) (q a)) <
            ENNReal.ofReal (L a) →
          (G a s).scalarCurvature y ≤ 4 ∧
          (G a s).riemannCurvatureNorm y ≤ 4) ∧
        IsKappaNoncollapsedOn (G a) (Iic 0) κ ∞ ∧
        ∀ d : ℝ, 0 < d → d ≤ L a → 4 ≤ d⁻¹ ^ 2 →
          letI : EMetricSpace (WithMetric (G a 0)) := .ofRiemannianMetric I _
          κ * ENNReal.ofReal d ^ Module.finrank ℝ E ≤
            riemannianVolume I _
              (Metric.eball (toWithMetric (G a 0) (q a)) (ENNReal.ofReal d)) := by
  have hselect (a : A) := (hg a).exists_parabolicRescale_scalarCurvature_eq_one_le_riemannianVolume
    (x a) (hr a) (hx a) (hcompact a) (hmono a) (hpos a)
  choose q Q hQ L hq hQeq _ hL hnormal hcurv hnoncollapse hvol using hselect
  exact ⟨q, Q, L, hQ, tendsto_atTop_mono hL hscale,
    fun a ↦ ⟨hq a, hQeq a, hnormal a, hcurv a, hnoncollapse a, hvol a⟩⟩

end TauCeti.Manifold
