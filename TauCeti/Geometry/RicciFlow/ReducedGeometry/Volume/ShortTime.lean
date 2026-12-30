/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module


public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Comparison
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Comparison
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.MeasureTheory.VolumeGrowth
import TauCeti.Topology.Instances.ENNReal

/-!
# Short-time reduced volume

The reduced-distance comparisons bound the reduced volume by integrals of Gaussians for
the terminal metric. Their common limit follows from the small-ball volume ratio and a
global power bound for balls about the base point. The terminal metric can be complete
and noncompact if the curvature and metric comparisons hold uniformly on shrinking slabs.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 7.26, gives
  a short-time limit of `(4π) ^ (n/2)` for their reduced volume. The normalization here
  divides by this constant. On a compact terminal slab, joint continuity of the metric
  coefficients and scalar curvature gives the uniform bounds for the Gaussian comparison.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

open Bundle Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

section TerminalSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {a T : ℝ}

private theorem eventually_inner_comparison_on_terminal_slab [CompactSpace M] (ha : a < T)
    (hg : IsContinuousMetricFamilyOn g (Icc a T)) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (T - τ) T, ∀ x (v : TangentSpace I x),
      (g t).inner x v v ≤ c ^ 2 * (g T).inner x v v ∧
      (g T).inner x v v ≤ c ^ 2 * (g t).inner x v v := by
  have hnear := isCompact_univ.eventually_inner_comparison_nhdsWithin_of_continuousOn
    (t₀ := T) (s := Icc a T) (g := g) ⟨ha.le, le_rfl⟩ (isContinuousMetricFamilyOn_iff.mp hg) hc
  obtain ⟨δ, hδ, hmet⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hnear)
  filter_upwards [
    (eventually_lt_nhds (lt_sub_iff_add_lt.mpr (by simpa only [zero_add] using ha))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with τ hτa hτδ t ht
  have hsub : Icc (T - τ) T ⊆ Icc a T := Icc_subset_Icc_left (by linarith)
  intro x v
  refine hmet t ?_ (hsub ht) x (mem_univ x) v
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith [ht.1]

variable [I.Boundaryless] [PreconnectedSpace M] {S : Set ℝ}

open Bundle.ContMDiffRiemannianMetric

/-- The Gaussian limit with the volume-distortion and scalar-curvature weights. -/
private theorem tendsto_weighted_gaussianMass [T3Space M] [LindelofSpace M]
    (G : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (p : M) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : let : MetricSpace (WithMetric G) := TauCeti.MetricSpace.ofRiemannianMetric I _
      ∀ r > 0, riemannianVolume I (WithMetric G) (ball (WithMetric.toWithMetric G p) r) ≤
        C * ENNReal.ofReal r ^ finrank ℝ E) {b : ℝ} (hb : 0 < b) (B : ℝ) :
    Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (b ^ finrank ℝ E * Real.exp (B * τ / 3)) *
      G.gaussianMass p τ b) (𝓝[>] 0) (𝓝 ((ENNReal.ofReal b ^ finrank ℝ E) ^ 2)) := by
  have hc : Continuous (fun τ : ℝ ↦
      ENNReal.ofReal (b ^ finrank ℝ E * Real.exp (B * τ / 3))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one, ENNReal.ofReal_pow hb.le] at h
  simpa only [pow_two] using ENNReal.Tendsto.mul h (Or.inr (by finiteness))
    (G.tendsto_gaussianMass p hC hbound hb) (Or.inr (by finiteness))

private theorem gaussianDistortion_lt {c : ℝ} (hc : 1 < c) (n : ℕ) :
    (ENNReal.ofReal c ^ n) ^ 2 < ENNReal.ofReal c ^ (2 * n + 1) := by
  have hc₀ : 0 ≤ c := (zero_lt_one.trans hc).le
  simp only [← ENNReal.ofReal_pow hc₀, ← ENNReal.ofReal_pow (pow_nonneg hc₀ _),
    ← pow_mul, mul_comm n 2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 <| by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) hc

private theorem gaussianDistortion_inv_lt {c : ℝ} (hc : 1 < c) (n : ℕ) :
    (ENNReal.ofReal c ^ (2 * n + 1))⁻¹ < (ENNReal.ofReal c⁻¹ ^ n) ^ 2 := by
  have hc₀ : 0 < c := zero_lt_one.trans hc
  rw [ENNReal.ofReal_inv_of_pos hc₀, ← ENNReal.inv_pow, ← ENNReal.inv_pow]
  exact ENNReal.inv_lt_inv.2 (gaussianDistortion_lt hc n)

/-- Reduced volume tends to one for a complete terminal metric with a global ball power
bound about the center. On a closed slab the metric coefficients and scalar curvature are
jointly continuous; the curvature is uniformly bounded at interior times. The eventual
two-sided squared-norm comparison includes the initial slice to control volume distortion. -/
public theorem tendsto_reducedVolume_nhdsGT_zero_of_measure_ball_le [T3Space M] [LindelofSpace M]
    (p : M) (ha : a < T) (hS : Icc a T ⊆ S) (hg : IsContinuousMetricFamilyOn g (Icc a T))
    (hscalar : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc a T ×ˢ univ))
    (hcomplete : let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g T))) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      ∀ r > 0, riemannianVolume I (WithMetric (g T)) (ball (WithMetric.toWithMetric (g T) p) r) ≤
        C * ENNReal.ofReal r ^ finrank ℝ E)
    {B : ℝ} (hB : ∀ t ∈ Ioo a T, ∀ x : M, |(g t).scalarCurvature x| ≤ B)
    (hinner : ∀ c : ℝ, 1 < c → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ t ∈ Ico (T - τ) T,
      ∀ x (v : TangentSpace I x),
        (g t).inner x v v ≤ c ^ 2 * (g T).inner x v v ∧
        (g T).inner x v v ≤ c ^ 2 * (g t).inner x v v) :
    Tendsto (reducedVolume I g S T p) (𝓝[>] 0) (𝓝 1) := by
  have hcmp (c : ℝ) (hc : 1 < c) : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (c⁻¹ ^ finrank ℝ E * Real.exp (-(B * τ / 3))) *
          (g T).gaussianMass p τ c⁻¹ ≤ reducedVolume I g S T p τ ∧
        reducedVolume I g S T p τ ≤ ENNReal.ofReal (c ^ finrank ℝ E * Real.exp (B * τ / 3)) *
          (g T).gaussianMass p τ c := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (lt_sub_iff_add_lt.mpr (by simpa only [zero_add] using ha))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
      hinner c hc] with τ hτ hτa hmet
    have hsub : Icc (T - τ) T ⊆ Icc a T := Icc_subset_Icc_left (by linarith)
    have hsub' : Ioo (T - τ) T ⊆ Ioo a T := Ioo_subset_Ioo (by linarith) le_rfl
    have hs : T - τ ∈ Ico (T - τ) T := ⟨le_rfl, sub_lt_self _ hτ⟩
    exact ⟨gaussianMass_le_reducedVolume hcomplete hτ (zero_lt_one.trans hc) (hg.mono hsub)
      (hscalar.mono (prod_mono_left hsub))
      (hsub.trans hS) (fun t ht x ↦ (abs_le.mp (hB t (hsub' ht) x)).2)
      (fun t ht x v ↦ (hmet t (Ioo_subset_Ico_self ht) x v).1) (fun x v ↦ (hmet _ hs x v).2),
      reducedVolume_le_gaussianMass (zero_lt_one.trans hc)
        (fun t ht x ↦ (abs_le.mp (hB t (hsub' ht) x)).1)
        (fun t ht x v ↦ (hmet t (Ioo_subset_Ico_self ht) x v).2) (fun x v ↦ (hmet _ hs x v).1)⟩
  let n := finrank ℝ E
  refine ENNReal.tendsto_of_eventually_mul_bounds (r := 0) (fun _ ↦ 1) (2 * n + 1)
    continuousAt_const ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 1 < c)
  have hc₀ := zero_lt_one.trans hc
  have hlow := tendsto_weighted_gaussianMass (g T) p hC hbound (inv_pos.mpr hc₀) (-B)
  have hup := tendsto_weighted_gaussianMass (g T) p hC hbound hc₀ B
  let D := ENNReal.ofReal c ^ (2 * n + 1)
  have hD₀ : D ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hc₀).ne'
  have hDt : D ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  filter_upwards [hcmp c hc, hlow.eventually (eventually_gt_nhds (gaussianDistortion_inv_lt hc n)),
    hup.eventually (eventually_lt_nhds (gaussianDistortion_lt hc n))] with τ hτ hL hU
  have hL' : D⁻¹ ≤ reducedVolume I g S T p τ :=
    hL.le.trans (by simpa only [neg_mul, neg_div] using hτ.1)
  refine ⟨by simpa only [mul_one] using hτ.2.trans hU.le, ?_⟩
  calc
    1 = D * D⁻¹ := (ENNReal.mul_inv_cancel hD₀ hDt).symm
    _ ≤ D * reducedVolume I g S T p τ := mul_le_mul_right hL' D

/-- On a compact preconnected boundaryless manifold, reduced volume tends to one at the
terminal time of a nontrivial closed slab with jointly continuous metric and scalar curvature. -/
public theorem tendsto_reducedVolume_nhdsGT_zero [T2Space M] [CompactSpace M]
    (p : M) (ha : a < T) (hS : Icc a T ⊆ S) (hg : IsContinuousMetricFamilyOn g (Icc a T))
    (hscalar : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc a T ×ˢ univ)) :
    Tendsto (reducedVolume I g S T p) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    hscalar
  let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let μ := riemannianVolume I (WithMetric (g T))
  have hball := tendsto_riemannianVolume_ball_div_pow_nhdsGT_zero (I := I)
    (WithMetric.toWithMetric (g T) p)
  have hgrowth := μ.hasEuclideanVolumeGrowth_of_isFiniteMeasure (finrank ℝ E)
  obtain ⟨C, hC, hbound⟩ := hgrowth.exists_measure_ball_le_mul_pow_of_tendsto _
    (unitBallVolume_ne_top _) hball
  refine tendsto_reducedVolume_nhdsGT_zero_of_measure_ball_le p ha hS hg hscalar (by infer_instance)
    hC hbound (B := B) ?_ ?_
  · intro t ht x
    simpa only [Real.norm_eq_abs] using hB (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩
  · intro c hc
    filter_upwards [eventually_inner_comparison_on_terminal_slab ha hg hc] with τ hmet
    intro t ht
    exact hmet t (Ico_subset_Icc_self ht)

/-- A jointly smooth metric family supplies both continuity hypotheses for the compact
short-time limit. -/
public theorem tendsto_reducedVolume_nhdsGT_zero_of_isSmoothMetricFamilyOn
    [T2Space M] [CompactSpace M]
    (p : M) (ha : a < T) (hS : Icc a T ⊆ S) (hg : IsSmoothMetricFamilyOn g (Icc a T)) :
    Tendsto (reducedVolume I g S T p) (𝓝[>] 0) (𝓝 1) :=
  tendsto_reducedVolume_nhdsGT_zero p ha hS hg.isContinuousMetricFamilyOn
    (continuousOn_scalarCurvature_Icc g hg)

end TerminalSlab

end TauCeti.Manifold

/-- The reduced volume of a smooth Ricci flow on a compact preconnected boundaryless manifold
tends to one through positive backward times on an admissible terminal slab. -/
public theorem TauCeti.IsRicciFlowOn.tendsto_reducedVolume_nhdsGT_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [PreconnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {S : Set ℝ} {a T : ℝ} (hflow : TauCeti.IsRicciFlowOn g (Icc a T))
    (p : M) (ha : a < T) (hS : Icc a T ⊆ S) :
    Tendsto (TauCeti.Manifold.reducedVolume I g S T p) (𝓝[>] 0) (𝓝 1) :=
  TauCeti.Manifold.tendsto_reducedVolume_nhdsGT_zero_of_isSmoothMetricFamilyOn
    p ha hS hflow.isSmoothMetricFamilyOn
