/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover

/-!
# The Sobolev class of a `Cᵏ` section depends continuously on the section

Let `V → M` be a `Cᵏ` real vector bundle with finite-dimensional model fibre over a manifold
without boundary modelled on a finite-dimensional real inner product space, and let `A` be a finite
bundle atlas, so that `M` is compact. The `Cᵏ` sections of `V` carry the topology
`ContMDiffSection.frameTopology` of uniform convergence of the derivatives through order `k`, which
is that of a Banach space and does not depend on the covering family of frames used to define it.
This file shows that the linear map `TauCeti.SobolevSection.ofContMDiffSection` into `W^{k,p}(V)`
is continuous for this topology, for every `1 ≤ p ≤ ∞`.

The proof uses the closed graph theorem. If `s_n → s` in `Cᵏ` and the Sobolev classes of the `s_n`
converge to `w` in `W^{k,p}(V)`, then the chart data of `w` are limits in `Lᵖ`, hence almost
everywhere along a subsequence, of the chart coordinates of the `s_n`. These converge pointwise to
the chart coordinates of `s`, so `w` is the Sobolev class of `s`.

## Main result

* `TauCeti.SobolevSection.continuous_ofContMDiffSection`: the map from `Cᵏ` sections to `W^{k,p}(V)`
  is continuous.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
-/

public section

noncomputable section

open Bundle ContMDiffSection Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti.SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ) [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
variable {A μ p k} in
/-- If `Cᵏ` sections converge pointwise to a `Cᵏ` section `s` and their Sobolev classes converge in
`W^{k,p}(V)`, then the limit of the classes is the class of `s`. -/
theorem eq_ofContMDiffSection_of_tendsto {u : ℕ → Cₛ^k⟮𝓘(ℝ, E); F, V⟯}
    {s : Cₛ^k⟮𝓘(ℝ, E); F, V⟯} {w : SobolevSection A μ p k}
    (hu : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (s x)))
    (hw : Tendsto (fun n ↦ ofContMDiffSection A μ p k (u n)) atTop (𝓝 w)) :
    w = ofContMDiffSection A μ p k s := by
  refine eq_of_ae_eq_coord (s := s) (fun (i : Fin A.n) ↦ ?_)
    (chartValueL_ofContMDiffSection_ae A μ p k s)
  have hlim := (((A.sectionChartData.chartValueL μ p k i).continuous.comp
    continuous_subtypeVal).tendsto w).comp hw
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 fun n ↦ chartValueL_ofContMDiffSection_ae A μ p k (u n) i,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ hy
  refine tendsto_nhds_unique h₁ ?_
  -- At a point of the chart image the coordinates depend continuously on the value of the section.
  have hb := (A.image_subset_target_inter_preimage_baseSet i hy).2
  have hc := (((A.triv i).continuousLinearEquivAt ℝ _ hb).continuous.tendsto _).comp
    ((hu ((A.chart i).symm y)).comp hns.tendsto_atTop)
  rw [A.coord_def i s y]
  exact hc.congr fun n ↦ ((h₂ (ns n)).trans (A.coord_def i (u (ns n)) y)).symm

/-- **`Cᵏ` convergence implies `W^{k,p}` convergence.** The linear map sending a `Cᵏ` section of `V`
to its class in `W^{k,p}(V)` is continuous for the topology of uniform convergence of the
derivatives through order `k`, defined by any covering family of `Cᵏ` frames, and every
`1 ≤ p ≤ ∞`. -/
theorem continuous_ofContMDiffSection {κ : Type*} (e : κ → Trivialization F (π F V))
    [∀ j, MemTrivializationAtlas (e j)] (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)
    (hcover : ∀ x, ∃ j, x ∈ U j) :
    letI := frameTopology (I := 𝓘(ℝ, E)) (n := k) e U hU
    Continuous (ofContMDiffSection A μ p k) := by
  have := A.compactSpace
  -- The topology is that of the Banach space of `Cᵏ` sections for a finite atlas.
  obtain ⟨N, r, c, K, hK⟩ :=
    exists_finite_compact_chart_cover_of_opens_cover (I := 𝓘(ℝ, E)) U hcover
  have hcover' := cover_of_extChartAt_cover (extChartAt_cover_of_interior_cover hK)
  rw [frameTopology_eq_of_covers e U hU hcover (fun i ↦ e (r i)) (fun i ↦ U (r i))
    (fun i ↦ hU (r i)) hcover']
  let _ := finiteAtlasNormedAddCommGroup k (fun i ↦ e (r i)) (fun i ↦ U (r i)) (fun i ↦ hU (r i)) hK
  let _ := finiteAtlasNormedSpace k (fun i ↦ e (r i)) (fun i ↦ U (r i)) (fun i ↦ hU (r i)) hK
  have := completeSpace_finiteAtlas k (fun i ↦ e (r i)) (fun i ↦ U (r i)) (fun i ↦ hU (r i)) hK
  exact (ofContMDiffSection A μ p k).continuous_of_seq_closed_graph fun u s w hu hw ↦
    eq_ofContMDiffSection_of_tendsto (fun x ↦ ((continuous_eval_const _ _ _ hcover' x).tendsto
      s).comp hu) hw

end TauCeti.SobolevSection
