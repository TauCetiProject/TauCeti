/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Relative compactness of martingale paths at countably many times

A Banach-valued martingale on a σ-finite filtration has almost surely totally bounded image on any
fixed countable set of times bounded above, even if that set has no lower bound. In infinite
dimension this is stronger than boundedness. The same holds for martingales on a cover
(`TauCeti.MartingaleOnCover`), whose levels need not be integrable, on the times up to `n` as soon
as the level at `n` lies in `Lᵖ` for some `1 ≤ p < ∞`.
To obtain a finite net, approximate the terminal value in `Lᵖ` by a simple function. Its
conditional expectations stay in the compact convex hull of its range almost surely, and
Doob's weak maximal inequality controls the approximation error at all the sampled times.

Consequently one countable set of scalar tests suffices to detect convergence along *every*
filter supported on those times up to any horizon, outside a single null set. In particular
the one-sided limits needed for càdlàg modifications can be tested on real processes of the form
`t ↦ ‖M t ω - e‖`. The Banach space need not be separable or have the Radon–Nikodým property.

## Provenance

The total boundedness argument follows Rémy Degenne's
`BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean` in
[brownian-motion](https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Apache 2.0, © 2026 Rémy Degenne).
The proofs here use Tau Ceti's weak Doob inequality on σ-finite filtrations and
`TauCeti.tendsto_of_tendsto_dist_of_mapClusterPt`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti.MartingaleOnCover

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ι → Ω → E} {S : Set ι} {n : ι} {p : ℝ≥0∞}

/-- **Weak maximal inequality for approximation by conditional expectations.** For `1 ≤ r < ∞`,
the `Lʳ` error of approximating `f n` by an integrable `g` controls the measure of the event that
the conditional expectations of `g` miss `f` by more than `ε` at some time `j ≤ n`. -/
private theorem rpow_mul_measure_le_eLpNorm_sub_rpow [Countable ι] (hf : MartingaleOnCover f ℱ μ)
    {g : Ω → E} (hg : Integrable g μ) {r : ℝ} (hr : 1 ≤ r) (ε : ℝ) :
    ENNReal.ofReal ε ^ r *
        μ {ω | ENNReal.ofReal ε < ⨆ j ≤ n, ‖f j ω - μ[g | ℱ j] ω‖ₑ} ≤
      eLpNorm (f n - g) (ENNReal.ofReal r) μ ^ r := by
  have hd := hf.sub (martingale_condExp g ℱ μ).martingaleOnCover
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hweak := rpow_mul_measure_le_eLorentzNorm_top_rpow (μ := μ)
    (f := fun ω ↦ ⨆ j ≤ n, ‖(f - fun j ↦ μ[g | ℱ j]) j ω‖ₑ) hr0 ε
  simp only [eNorm_eq_self, Pi.sub_apply] at hweak
  refine hweak.trans (ENNReal.rpow_le_rpow ?_ hr0.le)
  exact (hd.eLorentzNorm_biSup_eNorm_le_eLpNorm hr).trans <|
    ((hf.isRelativeCondExp le_rfl).sub hg.isRelativeCondExp_condExp
      (hf.sigmaIntegrable le_rfl) hg.sigmaIntegrable).eLpNorm_le (ENNReal.one_le_ofReal.2 hr)

/-- Almost every path has, up to time `n`, a finite `ε`-net. -/
private theorem ae_exists_finite_cover [Countable ι] (hf : MartingaleOnCover f ℱ μ) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hn : MemLp (f n) p μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ F : Set E, F.Finite ∧ (f · ω) '' Iic n ⊆ ⋃ y ∈ F, Metric.ball y ε := by
  rw [ae_iff]
  set A := {ω | ¬ ∃ F : Set E, F.Finite ∧ (f · ω) '' Iic n ⊆ ⋃ y ∈ F, Metric.ball y ε}
  by_contra hA
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  have hδ : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  -- If the failure set has positive measure, approximate finely enough to contradict it.
  obtain ⟨g, herr, hg⟩ := hn.exists_simpleFunc_eLpNorm_sub_lt hp_top
    (mul_ne_zero hδ (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hA)
      (inv_nonneg.2 hr0.le)).ne')
  have hgi := (SimpleFunc.memLp_iff_integrable hp_top).1 hg
  have hK := g.finite_range.isCompact_convexHull (𝕜 := ℝ)
  have hmem : ∀ᵐ ω ∂μ, ∀ j, μ[g | ℱ j] ω ∈ convexHull ℝ (range g) :=
    ae_all_iff.2 fun j ↦ (convex_convexHull ℝ _).condExp_mem (ℱ.le j) hgi hK.isClosed
      (.of_forall fun ω ↦ subset_convexHull ℝ _ (mem_range_self ω))
  obtain ⟨F, hF, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded _ (half_pos hε)
  -- The same net covers a path unless the uniform error exceeds half the radius.
  have hle : μ A ≤ μ {ω | ENNReal.ofReal (ε / 2) < ⨆ j ≤ n, ‖f j ω - μ[g | ℱ j] ω‖ₑ} := by
    apply measure_mono_ae
    filter_upwards [hmem] with ω hω hbad
    by_contra h
    refine hbad ⟨F, hF, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.mp (hcover (hω j))
    refine mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
    have hj' : ‖f j ω - μ[g | ℱ j] ω‖ ≤ ε / 2 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le, ofReal_norm]
      exact (le_iSup₂ (f := fun j (_ : j ≤ n) ↦ ‖f j ω - μ[g | ℱ j] ω‖ₑ) j hj).trans (not_lt.1 h)
    refine (dist_triangle _ (μ[g | ℱ j] ω) _).trans_lt ?_
    rw [dist_eq_norm, ← add_halves ε]
    exact add_lt_add_of_le_of_lt hj' (Metric.mem_ball.mp hdist)
  have hweak := hf.rpow_mul_measure_le_eLpNorm_sub_rpow (n := n) hgi hr (ε / 2)
  rw [ENNReal.ofReal_toReal hp_top] at hweak
  have hlt := ENNReal.rpow_lt_rpow herr hr0
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.rpow_inv_rpow hr0.ne'] at hlt
  exact hlt.not_ge ((mul_le_mul_right hle _).trans hweak)

/-- **Relative compactness of the past of a martingale on a cover.** On a σ-finite filtration, let
`f` be a Banach-valued martingale on a cover with `f n ∈ Lᵖ` for some `1 ≤ p < ∞`. Then on almost
every path the values at a countable set of times `j ≤ n` form a totally bounded set. The measure
may be infinite, and the set of times need not be bounded below. -/
theorem ae_totallyBounded_image (hf : MartingaleOnCover f ℱ μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hn : MemLp (f n) p μ) (hS : S.Countable) (hSn : ∀ j ∈ S, j ≤ n) :
    ∀ᵐ ω ∂μ, TotallyBounded ((f · ω) '' S) := by
  have := (hS.insert n).to_subtype
  have hg := hf.comp (Subtype.val_monotone (· ∈ insert n S))
  simp only [Metric.uniformity_basis_dist_inv_nat_succ.totallyBounded_iff, forall_const]
  refine ae_all_iff.mpr fun k ↦ ?_
  filter_upwards [hg.ae_exists_finite_cover (n := ⟨n, mem_insert n S⟩) hp hp_top hn
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)] with ω ⟨F, hF, hcover⟩
  refine ⟨F, hF, Subset.trans ?_ hcover⟩
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨⟨j, mem_insert_of_mem n hj⟩, hSn j hj, rfl⟩

end TauCeti.MartingaleOnCover

namespace MeasureTheory.Martingale

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : ι → Ω → E} {S : Set ι}

/-- **Relative compactness of sampled martingale paths.** Almost surely the values at
a countable set of times bounded above form a totally bounded set, hence have compact
closure in the Banach space. No path regularity is required. -/
theorem ae_totallyBounded_image (hM : Martingale M ℱ μ) (hS : S.Countable) (hb : BddAbove S) :
    ∀ᵐ ω ∂μ, TotallyBounded ((M · ω) '' S) := by
  obtain ⟨T, hT⟩ := hb
  exact hM.martingaleOnCover.ae_totallyBounded_image le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (hM.integrable T)) hS fun _ ht ↦ hT ht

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
