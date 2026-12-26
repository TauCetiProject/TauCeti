/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Measure.Ball.Radius

/-!
# The volume of geodesic spheres

The tangent sphere covers the intrinsic sphere under the exponential map
whenever a larger tangent ball is in the exponential domain. A positive-radius
tangent sphere is null for Haar measure and differentiable maps preserve nullity.
On a complete manifold, compactness of closed metric balls then gives
continuity of open-ball volume at every positive radius.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- A smooth Riemannian bundle is continuous, so it defines a volume measure. -/
local instance geodesicSpheresContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- An intrinsic sphere of positive radius has zero volume if a larger tangent ball is contained
in the exponential domain of its center. -/
theorem riemannianVolume_sphere_eq_zero_of_ball_subset_expDomain (p : M) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hR : ball (0 : TangentSpace I p) R ⊆ Manifold.expDomain I M p) :
    riemannianVolume I M (sphere p r) = 0 := by
  have hsub : sphere p r ⊆
      Manifold.riemannianExp I M p '' sphere (0 : TangentSpace I p) r := by
    intro q hq
    have hd : dist p q = r := by simpa only [mem_sphere, dist_comm] using hq
    obtain ⟨v, hv, hn⟩ :=
      Manifold.exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain hR
        (hd ▸ hrR)
    exact ⟨v, by simp only [mem_sphere, dist_zero_right, hn, hd], hv⟩
  let μ := (Module.finBasis ℝ (TangentSpace I p)).addHaar
  have ht : IsNullSet 𝓘(ℝ, TangentSpace I p) (sphere (0 : TangentSpace I p) r) :=
    (isNullSet_modelWithCornersSelf_iff μ).2 (Measure.addHaar_sphere_of_ne_zero μ 0 hr.ne')
  have hs : sphere (0 : TangentSpace I p) r ⊆ Manifold.expDomain I M p := by
    intro v hv
    refine hR ?_
    rw [mem_sphere] at hv
    exact mem_ball.2 (hv.trans_lt hrR)
  have he := ((Manifold.contMDiffOn_riemannianExp (I := I) p).mono hs).mdifferentiableOn
    (by simp)
  have himage := ht.image_of_mdifferentiableOn (TauCeti.finrank_tangentSpace (I := I) p).le he
  exact measure_mono_null hsub himage.riemannianVolume_eq_zero

/-- Every positive-radius sphere in a complete Riemannian manifold has zero volume. -/
theorem riemannianVolume_sphere_eq_zero_of_completeSpace [CompleteSpace M]
    (p : M) {r : ℝ} (hr : 0 < r) :
    riemannianVolume I M (sphere p r) = 0 := by
  have hd := Manifold.expDomain_eq_univ_of_completeSpace (I := I) p
  exact riemannianVolume_sphere_eq_zero_of_ball_subset_expDomain p hr (lt_add_one r)
    (hd ▸ subset_univ _)

/-- The volume of an open metric ball in a complete Riemannian manifold is continuous
in its positive radius. -/
theorem continuousAt_riemannianVolume_ball_of_completeSpace [CompleteSpace M]
    (p : M) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun s : ℝ ↦ riemannianVolume I M (ball p s)) r := by
  let : ProperSpace M := Manifold.properSpace_of_completeSpace I
  have hfinite : riemannianVolume I M (ball p (r + 1)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall p (r + 1)).measure_lt_top).ne
  exact (riemannianVolume I M).continuousAt_measure_ball_of_measure_sphere_eq_zero p
    (lt_add_one r) hfinite (riemannianVolume_sphere_eq_zero_of_completeSpace (I := I) p hr)

end TauCeti
