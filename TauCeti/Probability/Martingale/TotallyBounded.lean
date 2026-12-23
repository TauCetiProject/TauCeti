/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.MaximalInequality.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Relative compactness of martingale paths at countably many times

A Banach-valued martingale has almost surely totally bounded image on any fixed countable
set of times bounded above. In infinite dimension this is stronger than boundedness.
To obtain a finite net, approximate the terminal value in L¹ by a simple function. Its
conditional expectations stay in the compact convex hull of its range almost surely, and
Doob's maximal inequality controls the approximation error at all the sampled times.

Consequently one countable set of scalar tests suffices to detect convergence along *every*
filter supported on those times up to any horizon, outside a single null set. In particular
the one-sided limits needed for càdlàg modifications can be tested on real processes of the form
`t ↦ ‖M t ω - e‖`. The Banach space need not be separable or have the Radon–Nikodým property.

## Provenance

The total boundedness argument follows Rémy Degenne's
`BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean` in
[brownian-motion](https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Apache 2.0, © 2026 Rémy Degenne).
The proofs here use Tau Ceti's countable-time Doob inequality and
`TauCeti.tendsto_of_tendsto_dist_of_mapClusterPt`.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Martingale

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : ι → Ω → E} {S : Set ι} {T : ι}

/-- **Maximal inequality for approximation by conditional expectations.**
On a countable set of times up to `T`, the L¹ error of approximating `M T` by `g` controls
the measure of the event that the error reaches `ε`. The variable `g` need not be measurable
at time `T`. Taking `g = 0` gives the weak maximal inequality for the norm. -/
theorem mul_measure_exists_mem_le_norm_sub_condExp_le (hM : Martingale M ℱ μ)
    (hS : S.Countable) (hST : ∀ t ∈ S, t ≤ T) {g : Ω → E} (hg : Integrable g μ) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t ∈ S, (ε : ℝ) ≤ ‖M t ω - μ[g | ℱ t] ω‖} ≤ eLpNorm (M T - g) 1 μ := by
  have hN := hM.sub (martingale_condExp g ℱ μ)
  have hterm : M T - μ[g | ℱ T] =ᵐ[μ] μ[M T - g | ℱ T] :=
    ((hM.condExp_ae_eq (le_refl T)).symm.sub EventuallyEq.rfl).trans
      (condExp_sub (hM.integrable T) hg (ℱ T)).symm
  refine (hN.submartingale_norm.mul_measure_exists_mem_le_le_setIntegral_of_countable
    (fun _ _ ↦ norm_nonneg _) ε hS hST).trans ?_
  refine (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hN.integrable T).norm
    (.of_forall fun _ ↦ norm_nonneg _))).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm (hN.integrable T),
    ← eLpNorm_one_eq_lintegral_eNorm (hN.integrable T).aestronglyMeasurable]
  exact (eLpNorm_congr_ae hterm).le.trans (eLpNorm_condExp_le_eLpNorm _ le_rfl)

private theorem ae_exists_finite_cover (hM : Martingale M ℱ μ)
    (hS : S.Countable) (hST : ∀ t ∈ S, t ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ F : Set E, F.Finite ∧ (M · ω) '' S ⊆ ⋃ y ∈ F, Metric.ball y ε := by
  rw [ae_iff]
  set A := {ω | ¬ ∃ F : Set E, F.Finite ∧ (M · ω) '' S ⊆ ⋃ y ∈ F, Metric.ball y ε}
  by_contra hA
  -- If the failure set has positive measure, approximate finely enough to contradict it.
  let r : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hr : 0 < r := half_pos hε
  have hMT := memLp_one_iff_integrable.mpr (hM.integrable T)
  obtain ⟨g, herr, hg⟩ := hMT.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
    (mul_ne_zero (ENNReal.coe_ne_zero.mpr hr.ne') hA)
  have hgi := memLp_one_iff_integrable.mp hg
  have hK := g.finite_range.isCompact_convexHull (𝕜 := ℝ)
  have hmem : ∀ᵐ ω ∂μ, ∀ t ∈ S, μ[g | ℱ t] ω ∈ convexHull ℝ (range g) := by
    refine (ae_ball_iff hS).mpr fun t _ ↦ ?_
    exact (convex_convexHull ℝ _).condExp_mem (ℱ.le t) hgi hK.isClosed
      (.of_forall fun ω ↦ subset_convexHull ℝ _ (mem_range_self ω))
  obtain ⟨F, hF, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded _ (half_pos hε)
  -- The same net covers a path unless the uniform error reaches half the radius.
  have hle : μ A ≤ μ {ω | ∃ t ∈ S, (r : ℝ) ≤ ‖M t ω - μ[g | ℱ t] ω‖} := by
    apply measure_mono_ae
    filter_upwards [hmem] with ω hω hbad
    by_contra! h
    apply hbad
    refine ⟨F, hF, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.mp (hcover (hω t ht))
    refine mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
    apply lt_of_le_of_lt (dist_triangle _ (μ[g | ℱ t] ω) _)
    rw [dist_eq_norm, ← add_halves ε]
    exact add_lt_add (h t ht) (Metric.mem_ball.mp hdist)
  exact herr.not_ge ((mul_le_mul_of_nonneg_left hle zero_le).trans
    (hM.mul_measure_exists_mem_le_norm_sub_condExp_le hS hST hgi r))

/-- **Relative compactness of sampled martingale paths.** Almost surely the values at
a countable set of times bounded above form a totally bounded set, hence have compact
closure in the Banach space. No path regularity is required. -/
theorem ae_totallyBounded_image (hM : Martingale M ℱ μ) (hS : S.Countable) (hb : BddAbove S) :
    ∀ᵐ ω ∂μ, TotallyBounded ((M · ω) '' S) := by
  obtain ⟨T, hT⟩ := hb
  simp only [Metric.uniformity_basis_dist_inv_nat_succ.totallyBounded_iff, forall_const]
  exact ae_all_iff.mpr fun n ↦ hM.ae_exists_finite_cover hS (T := T) (fun _ ht ↦ hT ht)
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)

/-- Almost surely the sampled path has totally bounded image up to *every* time horizon,
even if the sampling set itself is unbounded. -/
theorem ae_forall_totallyBounded_image_inter_Iic (hM : Martingale M ℱ μ) (hS : S.Countable) :
    ∀ᵐ ω ∂μ, ∀ T : ι, TotallyBounded ((M · ω) '' (S ∩ Iic T)) := by
  by_cases hb : BddAbove S
  · filter_upwards [hM.ae_totallyBounded_image hS hb] with ω hω T
    exact hω.subset (image_mono inter_subset_left)
  have h : ∀ᵐ ω ∂μ, ∀ t ∈ S, TotallyBounded ((M · ω) '' (S ∩ Iic t)) :=
    (ae_ball_iff hS).mpr fun t _ ↦ hM.ae_totallyBounded_image (hS.mono inter_subset_left)
      (bddAbove_Iic.mono inter_subset_right)
  filter_upwards [h] with ω hω T
  obtain ⟨t, ht, hT⟩ := not_bddAbove_iff.mp hb T
  exact (hω t ht).subset (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hT.le)))

/-- Almost surely, convergence of a martingale along any filter concentrated on the sampled
times up to `T` is equivalent to convergence of the distances to a countable set of test points.
Both the test points and the exceptional set are independent of the horizon and the filter. -/
theorem exists_countable_ae_exists_tendsto_iff_forall_norm_sub (hM : Martingale M ℱ μ)
    (hS : S.Countable) :
    ∃ D : Set E, D.Countable ∧ ∀ᵐ ω ∂μ, ∀ (T : ι) (l : Filter ι), S ∩ Iic T ∈ l →
      ((∃ x, Tendsto (M · ω) l (𝓝 x)) ↔ ∀ e ∈ D, ∃ r, Tendsto (fun t ↦ ‖M t ω - e‖) l (𝓝 r)) := by
  have := hS.to_subtype
  have hsep : IsSeparable (⋃ t : S, range (M t)) :=
    .iUnion fun t ↦ (hM.stronglyAdapted t).isSeparable_range
  obtain ⟨D, hD, hsub⟩ := hsep
  refine ⟨D, hD, ?_⟩
  filter_upwards [hM.ae_forall_totallyBounded_image_inter_Iic hS] with ω hω T l hl
  constructor
  · rintro ⟨x, hx⟩ e _
    exact ⟨_, (hx.sub_const e).norm⟩
  intro hlim
  rcases eq_or_neBot l with rfl | hl'
  · exact ⟨0, tendsto_bot⟩
  have hcl : closure ((M · ω) '' (S ∩ Iic T)) ⊆ closure D := by
    apply isClosed_closure.closure_subset_iff.mpr
    rintro _ ⟨t, ht, rfl⟩
    exact hsub (mem_iUnion.mpr ⟨⟨t, ht.1⟩, mem_range_self ω⟩)
  have hK := (hω T).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨z, hz, hcluster⟩ := hK.exists_mapClusterPt (u := (M · ω)) (f := l)
    (le_principal_iff.mpr (mem_of_superset (image_mem_map hl) subset_closure))
  refine ⟨z, TauCeti.tendsto_of_tendsto_dist_of_mapClusterPt (hcl hz) ?_ hcluster⟩
  simpa only [dist_eq_norm] using hlim

end MeasureTheory.Martingale
