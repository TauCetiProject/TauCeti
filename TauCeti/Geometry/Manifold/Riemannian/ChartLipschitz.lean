/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Local pairwise Lipschitz bounds for Riemannian charts

An extended chart is Lipschitz on a neighborhood of its center for the ambient Riemannian
distance. A sufficiently short path between two points of a smaller ball stays in the
chart region where the tangent trivialization has bounded operator norm.
-/

public section

noncomputable section

open Bundle Filter Set Manifold
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [PseudoMetricSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- A Riemannian extended chart is Lipschitz for the ambient distance on a ball about its center. -/
theorem exists_lipschitzOnWith_extChartAt (x : M) :
    ∃ r > 0, ∃ C : ℝ≥0, LipschitzOnWith C (extChartAt I x) (Metric.ball x r) := by
  let ℓ : TangentSpace I x →L[ℝ] E :=
    (trivializationAt E (fun x : M ↦ TangentSpace I x) x).continuousLinearMapAt ℝ x
  have hℓ (v : E) : ℓ v = v := continuousLinearMapAt_trivializationAt_self (I := I) x v
  have hgood : {y | y ∈ (chartAt H x).source ∧
      ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) x).symmL ℝ x ∘L
        (trivializationAt E (fun x : M ↦ TangentSpace I x) x).continuousLinearMapAt ℝ y‖ < 2}
      ∈ 𝓝 x :=
    inter_mem (chart_source_mem_nhds H x)
      (eventually_norm_symmL_trivializationAt_self_comp_lt E (fun x : M ↦ TangentSpace I x) x
        one_lt_two)
  obtain ⟨c, hc, hsub⟩ := Metric.mem_nhds_iff.1 hgood
  refine ⟨c / 4, by positivity, 2 * ‖ℓ‖₊, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  have hy' : dist x y < c / 4 := by simpa only [Metric.mem_ball, dist_comm] using hy
  have hz' : dist x z < c / 4 := by simpa only [Metric.mem_ball, dist_comm] using hz
  have hyz : dist y z < c / 2 := by
    have := dist_triangle_left y z x
    linarith
  have hbound (δ : ℝ) (hδ : δ ∈ Ioo (dist y z) (c / 2)) :
      dist (extChartAt I x y) (extChartAt I x z) ≤ (2 * ‖ℓ‖) * δ := by
    have hδ₀ : 0 < δ := dist_nonneg.trans_lt hδ.1
    have hyzδ : riemannianEDist I y z < ENNReal.ofReal δ := by
      rw [← IsRiemannianManifold.out (I := I) y z, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ₀).2 hδ.1
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hyzδ zero_lt_one
    have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ Metric.ball x c := by
      have htravel : riemannianEDist I y (γ t) < ENNReal.ofReal δ :=
        ((riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl ht.1).trans
          (pathELength_mono le_rfl ht.2)).trans_lt hlen
      rw [← IsRiemannianManifold.out (I := I) y (γ t), edist_dist,
        ENNReal.ofReal_lt_ofReal_iff hδ₀] at htravel
      rw [Metric.mem_ball, dist_comm]
      have := dist_triangle x y (γ t)
      linarith [hδ.2]
    have hlength := ℓ.enorm_apply_extChartAt_sub_le_mul_pathELength zero_le_one hγ.contMDiffOn
      (fun t ht ↦ ⟨(hsub (hu t ht)).1, (hsub (hu t ht)).2.le⟩)
    rw [hγ0, hγ1, hℓ] at hlength
    have hfinite : ENNReal.ofReal (2 : ℝ) * ‖ℓ‖ₑ * ENNReal.ofReal δ ≠ ⊤ := by finiteness
    have hreal := ENNReal.toReal_mono hfinite (hlength.trans (by gcongr))
    simpa [← ofReal_norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₀.le,
      dist_eq_norm, norm_sub_rev] using hreal
  have : (𝓝[>] (dist y z)).NeBot := nhdsGT_neBot_of_exists_gt ⟨c / 2, hyz⟩
  have hlim : Tendsto (fun δ : ℝ ↦ (2 * ‖ℓ‖) * δ) (𝓝[>] (dist y z))
      (𝓝 ((2 * ‖ℓ‖) * dist y z)) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hyz] with δ hδ using hbound δ hδ

end TauCeti.Manifold
