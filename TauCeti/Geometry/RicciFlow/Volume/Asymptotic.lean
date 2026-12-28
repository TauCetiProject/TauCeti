/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Volume.BallComparison
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Asymptotic
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds

/-!
# Upper asymptotic volume ratios under Ricci flow

The upper asymptotic volume ratio is the upper limit of ball volume divided by radius to
the dimension. The additive error in the ball comparison disappears under this normalization,
so the upper asymptotic volume ratio is nonincreasing with one complete slice, nonnegative
scalar curvature at interior times and an absolute Ricci bound on each compact time interval.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Metric Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I ∞ M] [LindelofSpace M]

variable [I.Boundaryless]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {S : Set ℝ}

/-- With one complete slice and nonnegative scalar curvature at interior times, the upper
asymptotic volume ratio cannot increase if Ricci curvature is bounded on each closed time slab.
The bound may diverge towards the infinite past. -/
theorem IsRicciFlowOn.antitoneOn_riemannianUpperAsymptoticVolumeRatio
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) {c : ℝ} (hc : c ∈ S)
    (hcomplete : letI : MetricSpace (WithMetric (g c)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g c)))
    (hRic : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    (hscalar : ∀ t ∈ interior S, ∀ x, 0 ≤ (g t).scalarCurvature x)
    (p : M) : AntitoneOn (fun t ↦
      letI : MetricSpace (WithMetric (g t)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      riemannianUpperAsymptoticVolumeRatio I _ (toWithMetric (g t) p)) S := by
  intro s hs t ht hst
  let : MetricSpace (WithMetric (g s)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : MetricSpace (WithMetric (g t)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  have hsc : min s c ∈ S := min_rec' (· ∈ S) hs hc
  have htc : max t c ∈ S := max_rec' (· ∈ S) ht hc
  have hsub : Icc (min s c) (max t c) ⊆ S := hS.ordConnected.out hsc htc
  obtain ⟨K, hbound⟩ := hRic _ hsc _ htc ((min_le_left _ _).trans (hst.trans (le_max_left _ _)))
  have hRic' (q : ℝ) (hq : q ∈ Icc (min s c) (max t c)) (z : M) (v : TangentSpace I z) :
      |(g q).ricciTensor z v v| ≤ max K 0 * (g q).inner z v v := by
    have hnorm : 0 ≤ (g q).inner z v v := (g q).toRiemannianMetric.inner_self_nonneg z v
    exact (hbound q hq z v).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hnorm)
  have hopen : Ioo s t ⊆ interior S :=
    interior_maximal (Ioo_subset_Icc_self.trans (hS.ordConnected.out hs ht)) isOpen_Ioo
  simp only [riemannianUpperAsymptoticVolumeRatio_def, eball_ofReal]
  apply ENNReal.limsup_div_pow_le_of_eventually_le_comp_add (c :=
    (2 * (Module.finrank ℝ E : ℝ) * 1 + 4 * max K 0 / 1) * (t - s))
  exact Eventually.of_forall fun r ↦
    (hflow.mono hsub).riemannianVolume_ball_le_riemannianVolume_ball_add_of_abs_ricciTensor_le
      (convex_Icc _ _) ⟨min_le_left _ _, hst.trans (le_max_left _ _)⟩
      ⟨(min_le_left _ _).trans hst, le_max_left _ _⟩ hst (le_max_right K 0) zero_lt_one
      ⟨min_le_right _ _, le_max_right _ _⟩ hcomplete hRic' p r
      (fun q hq x _ ↦ hscalar q (hopen hq) x)

/-- With one complete slice, nonnegative Ricci curvature, and an upper Ricci bound on each
compact time interval, the upper asymptotic volume ratio is nonincreasing on `S`. -/
theorem IsRicciFlowOn.antitoneOn_riemannianUpperAsymptoticVolumeRatio_of_ricciTensor_nonneg
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) {c : ℝ} (hc : c ∈ S)
    (hcomplete : letI : MetricSpace (WithMetric (g c)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g c)))
    (hnonneg : ∀ t ∈ S, ∀ x (v : TangentSpace I x), 0 ≤ (g t).ricciTensor x v v)
    (hRic : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
      (g t).ricciTensor x v v ≤ K * (g t).inner x v v)
    (p : M) : AntitoneOn (fun t ↦
      letI : MetricSpace (WithMetric (g t)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      riemannianUpperAsymptoticVolumeRatio I _ (toWithMetric (g t) p)) S := by
  refine hflow.antitoneOn_riemannianUpperAsymptoticVolumeRatio hS hc hcomplete ?_ ?_ p
  · intro a ha b hb hab
    obtain ⟨K, hK⟩ := hRic a ha b hb hab
    refine ⟨K, fun t ht x v ↦ ?_⟩
    rw [abs_of_nonneg (hnonneg t (hS.ordConnected.out ha hb ht) x v)]
    exact hK t ht x v
  · intro t ht x
    refine ((g t).ricci_bounds_of_ricci_nonneg x ?_).1
    intro v
    simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using hnonneg t (interior_subset ht) x v

end TauCeti
