/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Analysis.Calculus.FDeriv.Homothety
import TauCeti.Data.Set.Function
import TauCeti.Geometry.Manifold.Diffeomorph.Extend.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Germ
import TauCeti.Geometry.Manifold.IsManifold.Interior.Boundary
import TauCeti.Topology.CompactOpen

/-!
# Compact-open comparison for diffeomorphisms

For a compact source, forgetting differentiability maps diffeomorphisms continuously and
injectively into the continuous maps with the compact-open topology, if the model of the source is
locally compact. This file determines when
that map is a topological embedding. For discrete targets, both the weak Whitney topology and the
topology induced from compact-open maps are discrete, although for different reasons.

For self-diffeomorphisms of order `1 ≤ n ≤ ∞` of a nonempty compact Hausdorff real manifold, the map
is an embedding only in dimension zero. In positive dimension take, for every `ε > 0`, a
diffeomorphism supported in the ball of radius `ε` in a chart which near the centre of the ball is
the homothety with factor `2`. As `ε` tends to `0` these converge to the identity in the
compact-open topology, while the difference of the first derivatives at the centre stays the
identity.

## Main results

* `Diffeomorph.toContinuousMap_injective` and `Diffeomorph.continuous_toContinuousMap`: the
  forgetful map is injective, and continuous for compact sources with locally compact models.
* `Diffeomorph.discreteTopology_compactOpen_induced`: the topology induced from compact-open maps is
  discrete for compact sources and discrete targets. For the weak Whitney topology this is
  `Diffeomorph.discreteTopology_weakWhitney`.
* `Diffeomorph.isEmbedding_toContinuousMap_of_discrete` and
  `Diffeomorph.isEmbedding_toContinuousMap_of_subsingleton`: the forgetful map is an embedding for
  discrete targets and for zero-dimensional source models.
* `Diffeomorph.not_isEmbedding_toContinuousMap_of_nontrivial` and
  `Diffeomorph.isEmbedding_toContinuousMap_iff_subsingleton`: for self-diffeomorphisms of order
  `1 ≤ n ≤ ∞` of a nonempty compact Hausdorff real manifold, the map is not an embedding in positive
  dimension, and is an embedding exactly when the model is zero-dimensional.
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

section Comparison

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

/-- A diffeomorphism is determined by the underlying continuous map. -/
theorem toContinuousMap_injective :
    Function.Injective (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap) :=
  fun _ _ h ↦ Diffeomorph.ext fun x ↦ by
    simpa only [ContMDiffMap.coe_toContinuousMap, coe_toContMDiffMap] using DFunLike.congr_fun h x

variable [CompactSpace M] [IsManifold I n M] [IsManifold J n N]

/-- For a compact source with a locally compact model, forgetting differentiability is continuous
from the weak Whitney topology on diffeomorphisms to the compact-open topology on continuous maps.
-/
theorem continuous_toContinuousMap [LocallyCompactSpace E] :
    Continuous (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      (continuous_toContMDiffMap.prodMap continuous_id)

variable [DiscreteTopology N]

omit [IsManifold I n M] [IsManifold J n N] in
/-- The topology induced by compact-open maps is discrete on diffeomorphisms with compact
source and discrete target. -/
theorem discreteTopology_compactOpen_induced :
    @DiscreteTopology (M ≃ₘ^n⟮I, J⟯ N)
      (.induced (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap)
        ContinuousMap.compactOpen) := by
  let _ : TopologicalSpace (M ≃ₘ^n⟮I, J⟯ N) :=
    .induced (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap)
      ContinuousMap.compactOpen
  exact (toContinuousMap_injective.isEmbedding_induced).discreteTopology

/-- The forgetful map is an embedding on diffeomorphisms with compact source and discrete target. -/
theorem isEmbedding_toContinuousMap_of_discrete :
    Topology.IsEmbedding (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap) := by
  have h₁ := discreteTopology_weakWhitney (I := I) (J := J) (M := M) (N := N) (n := n)
  have h₂ := discreteTopology_compactOpen_induced (I := I) (J := J) (M := M) (N := N) (n := n)
  refine ⟨⟨?_⟩, toContinuousMap_injective⟩
  exact h₁.eq_bot.trans h₂.eq_bot.symm

omit [DiscreteTopology N] in
/-- On compact manifolds with zero-dimensional models, the forgetful map is an embedding. -/
theorem isEmbedding_toContinuousMap_of_subsingleton [Subsingleton E] :
    Topology.IsEmbedding (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap) := by
  cases isEmpty_or_nonempty (M ≃ₘ^n⟮I, J⟯ N)
  · exact Topology.IsEmbedding.of_subsingleton _
  · obtain ⟨e⟩ := (inferInstance : Nonempty (M ≃ₘ^n⟮I, J⟯ N))
    let _ : DiscreteTopology M := I.discreteTopology M
    let _ : DiscreteTopology N := e.toHomeomorph.discreteTopology
    exact isEmbedding_toContinuousMap_of_discrete

end Comparison

section Real

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- For every `r > 0` there is a diffeomorphism of `E` which is the homothety with factor `2` near
its centre `y`, fixes every point outside the ball of radius `r`, and moves no point by more than
`2 * r`. -/
private theorem exists_diffeomorph_eventuallyEq_two_smul [FiniteDimensional ℝ E] {n : ℕ∞}
    (hn : 1 ≤ n) (y : E) {r : ℝ} (hr : 0 < r) :
    ∃ φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ z ∉ Metric.closedBall y r, φ z = z) ∧
      (∀ z, dist (φ z) z ≤ 2 * r) ∧ φ =ᶠ[𝓝 y] fun z ↦ (2 : ℝ) • z + -y := by
  obtain ⟨φ, K, -, hK, hφ, hφy⟩ := TauCeti.exists_diffeomorph_eventuallyEq_of_det_fderiv_pos hn
    (c := y) (g := fun z ↦ (2 : ℝ) • z + -y) (.of_forall fun z ↦ by fun_prop)
    (by rw [two_smul, add_neg_cancel_right])
    (by rw [TauCeti.det_fderiv_smul_add_const]; positivity) (Metric.closedBall_mem_nhds y hr)
  have hfix (z) (hz : z ∉ K) : φ z = z := hφ hz
  refine ⟨φ, fun z hz ↦ hfix z fun h ↦ hz (hK h), fun z ↦ ?_, hφy⟩
  by_cases hz : z ∈ K
  · have h₁ := Metric.mem_closedBall.1 (hK ((EquivLike.injective φ).mapsTo_of_eq_self hfix hz))
    have h₂ := Metric.mem_closedBall.1 (hK hz)
    linarith [dist_triangle_right (φ z) z y]
  · rw [hfix z hz, dist_self]
    positivity

/-- Diffeomorphisms `F k` of the model space which fix the points outside a compact subset `K` of
the chart and move no point by more than `δ k`, where `δ` tends to `0`, extend to diffeomorphisms of
`M` which converge to the identity in the compact-open topology. -/
private theorem tendsto_chartExtend_toContinuousMap [T2Space M] {n : ℕ∞ω} [IsManifold I n M]
    {x : M} {K : Set E} (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I x).target)
    (F : ℕ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (hfix : ∀ k, ∀ z ∉ K, F k z = z) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hF : ∀ k z, dist (F k z) z ≤ δ k) :
    Tendsto (fun k ↦ ((F k).chartExtend x hK hKt (hfix k)).toContMDiffMap.toContinuousMap)
      atTop (𝓝 (Diffeomorph.refl I M n).toContMDiffMap.toContinuousMap) := by
  apply ContinuousMap.tendsto_nhds_of_forall_tendsto_prod
  intro z
  simp only [ContMDiffMap.coe_toContinuousMap, coe_toContMDiffMap, coe_chartExtend, coe_refl, id_eq]
  by_cases hz : z ∈ (extChartAt I x).symm '' K
  · obtain ⟨p, hp, rfl⟩ := hz
    have hpTarget : p ∈ (extChartAt I x).target := interior_subset (hKt hp)
    have hsymm : ContinuousAt (extChartAt I x).symm p :=
      (continuousOn_extChartAt_symm x).continuousAt (mem_interior_iff_mem_nhds.1 (hKt hp))
    have hchart : Tendsto (fun q : ℕ × M ↦ extChartAt I x q.2)
        (atTop ×ˢ 𝓝 ((extChartAt I x).symm p)) (𝓝 p) := by
      simpa only [Function.comp_def, (extChartAt I x).right_inv hpTarget] using
        (continuousAt_extChartAt' ((extChartAt I x).map_target hpTarget)).tendsto.comp tendsto_snd
    have hFp : Tendsto (fun q : ℕ × M ↦ F q.1 (extChartAt I x q.2))
        (atTop ×ˢ 𝓝 ((extChartAt I x).symm p)) (𝓝 p) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun q ↦ dist_triangle _ (extChartAt I x q.2) p) ?_)
      simpa only [add_zero] using (squeeze_zero (fun _ ↦ dist_nonneg) (fun q : ℕ × M ↦ hF q.1 _)
        (hδ.comp tendsto_fst)).add (tendsto_iff_dist_tendsto_zero.1 hchart)
    apply (hsymm.tendsto.comp hFp).congr'
    filter_upwards [prod_mem_prod univ_mem
      (extChartAt_source_mem_nhds' ((extChartAt I x).map_target hpTarget))] with q hq
    rw [Function.comp_apply, TauCeti.chartExtend_of_mem hq.2]
  · have hclosed : IsClosed ((extChartAt I x).symm '' K) :=
      (hK.image_of_continuousOn
        ((continuousOn_extChartAt_symm x).mono (hKt.trans interior_subset))).isClosed
    apply tendsto_snd.congr'
    filter_upwards [prod_mem_prod univ_mem (hclosed.isOpen_compl.mem_nhds hz)] with q hq
    exact (TauCeti.chartExtend_eq_self (hfix q.1) hq.2).symm

/-- If a diffeomorphism of the model space is the homothety with factor `2` near the image of `x`,
then the derivative at `x` of its extension to `M`, read in the chart, has distance `1` from that of
the identity. -/
private theorem dist_iteratedFDerivWithin_chartExtend [Nontrivial E] [T2Space M] {n : ℕ∞ω}
    [IsManifold I n M] {x : M} (hx : I.IsInteriorPoint x) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x).target) (φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hfix : ∀ z ∉ K, φ z = z)
    (hφ : φ =ᶠ[𝓝 (extChartAt I x x)] fun z ↦ (2 : ℝ) • z + -extChartAt I x x) :
    dist (iteratedFDerivWithin ℝ 1
        (extChartAt I x ∘ (φ.chartExtend x hK hKt hfix).toContMDiffMap ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x x))
      (iteratedFDerivWithin ℝ 1
        (extChartAt I x ∘ (Diffeomorph.refl I M n).toContMDiffMap ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x x)) = 1 := by
  have hy := mem_extChartAt_target (I := I) x
  have hu := uniqueDiffOn_extChartAt_target (I := I) x _ hy
  have hφ' : (extChartAt I x ∘ (φ.chartExtend x hK hKt hfix).toContMDiffMap ∘
      (extChartAt I x).symm) =ᶠ[𝓝[(extChartAt I x).target] (extChartAt I x x)]
        fun z ↦ (2 : ℝ) • z + -extChartAt I x x := by
    filter_upwards [self_mem_nhdsWithin, hφ.filter_mono nhdsWithin_le_nhds] with w hw hφw
    have hφt : φ w ∈ (extChartAt I x).target :=
      ((EquivLike.injective φ).apply_mem_iff_of_eq_self hfix (hKt.trans interior_subset) w).2 hw
    rw [Function.comp_apply, Function.comp_apply, coe_toContMDiffMap,
      chartExtend_extChartAt_symm hw, (extChartAt I x).right_inv hφt, hφw]
  have hid : (extChartAt I x ∘ (Diffeomorph.refl I M n).toContMDiffMap ∘
      (extChartAt I x).symm) =ᶠ[𝓝[(extChartAt I x).target] (extChartAt I x x)] id := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Function.comp_apply, Function.comp_apply, coe_toContMDiffMap, coe_refl, id_eq, id_eq,
      (extChartAt I x).right_inv hw]
  have hd : fderivWithin ℝ (fun z ↦ (2 : ℝ) • z + -extChartAt I x x) (extChartAt I x).target
      (extChartAt I x x) = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)),
      TauCeti.fderiv_smul_add_const]
  rw [hφ'.iteratedFDerivWithin_eq (hφ'.eq_of_nhdsWithin hy) 1,
    hid.iteratedFDerivWithin_eq (hid.eq_of_nhdsWithin hy) 1,
    dist_iteratedFDerivWithin_one _ _ hu hu, hd, fderivWithin_id hu, dist_eq_norm, two_smul,
    add_sub_cancel_right, ContinuousLinearMap.norm_id]

/-- On a nonempty compact Hausdorff real manifold with a positive-dimensional model, forgetting
differentiability is not a topological embedding of the `C^n` self-diffeomorphisms, `1 ≤ n ≤ ∞`,
into the continuous maps with the compact-open topology. -/
theorem not_isEmbedding_toContinuousMap_of_nontrivial [Nontrivial E] [Nonempty M] [CompactSpace M]
    [T2Space M] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) :
    ¬ Topology.IsEmbedding
      (fun f : M ≃ₘ^(↑n)⟮I, I⟯ M ↦ f.toContMDiffMap.toContinuousMap) := by
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have := LocallyCompactSpace.of_locallyCompact_manifold M I
  have := FiniteDimensional.of_locallyCompactSpace (𝕜 := ℝ) (E := E)
  have := FiniteDimensional.proper ℝ E
  intro hemb
  obtain ⟨x, hx⟩ := (I.dense_interior (M := M) (zero_lt_one.trans_le hn').ne').nonempty
  set y := extChartAt I x x
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)))
  have hrk (k : ℕ) : 0 < r / ((k + 1 : ℕ) : ℝ) := by positivity
  choose φ hfix hdist hφ using fun k ↦ exists_diffeomorph_eventuallyEq_two_smul hn y (hrk k)
  have hfix' (k) (z) (hz : z ∉ Metric.closedBall y r) : φ k z = z := hfix k z fun h ↦
    hz (Metric.closedBall_subset_closedBall (div_le_self hr.le (by simp)) h)
  have hK := isCompact_closedBall y r
  have hδ : Tendsto (fun k : ℕ ↦ 2 * (r / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat r).comp
      (tendsto_add_atTop_nat 1)).const_mul 2
  -- If the map were an embedding, the extensions of the `φ k` would converge in `C^1`.
  have hG : Tendsto (fun k ↦ ((φ k).chartExtend x hK hrt (hfix' k)).toContMDiffMap) atTop
      (𝓝 (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap) :=
    continuous_toContMDiffMap.continuousAt.tendsto.comp <| hemb.tendsto_nhds_iff.2 <|
      tendsto_chartExtend_toContinuousMap hK hrt φ hfix' hδ hdist
  have hvis : (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap
      ((extChartAt I x).symm y) ∈ (extChartAt I x).source := by
    rw [coe_toContMDiffMap, coe_refl, id_eq, extChartAt_to_inv]
    exact mem_extChartAt_source x
  have hderiv := (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt
    (mem_extChartAt_target x) hvis hn').comp
      (hG.prodMk (tendsto_const_nhdsWithin (mem_extChartAt_target x)))
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 hderiv) 1 one_pos).exists
  exact hk.ne (dist_iteratedFDerivWithin_chartExtend hx hK hrt (φ k) (hfix' k) (hφ k))

/-- For a nonempty compact Hausdorff real manifold and `1 ≤ n ≤ ∞`, the forgetful map from the `C^n`
self-diffeomorphisms to the continuous maps with the compact-open topology is an embedding exactly
when the model is zero-dimensional. -/
theorem isEmbedding_toContinuousMap_iff_subsingleton [Nonempty M] [CompactSpace M] [T2Space M]
    {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) :
    Topology.IsEmbedding
      (fun f : M ≃ₘ^(↑n)⟮I, I⟯ M ↦ f.toContMDiffMap.toContinuousMap) ↔ Subsingleton E := by
  rw [← not_nontrivial_iff_subsingleton, iff_not_comm]
  exact ⟨fun hE ↦ let _ : Nontrivial E := hE; not_isEmbedding_toContinuousMap_of_nontrivial hn,
    fun h ↦ Classical.byContradiction fun hE ↦ h
      (let _ : Subsingleton E := not_nontrivial_iff_subsingleton.1 hE
       isEmbedding_toContinuousMap_of_subsingleton)⟩

end Real

end Diffeomorph
