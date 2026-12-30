/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Restriction
import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.ChangeOfVariables

/-!
# Restriction of `𝓓'_Γ(M)` to open subsets, and locality of the normal topology

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
`Γ` a set of covectors of `M`, `U` an open subset of `M`, and `𝕜` a field between `ℝ` and `ℂ`. The
restriction to `U` of a scalar distribution `T` with values in `𝕜` and wave front set in `Γ`, that
is its pullback along the inclusion (`TauCeti.BundleDistribution.pullback_subtypeVal_apply`), has
its wave front set in the part `Γ|_U` of `Γ` over `U`
(`TauCeti.CotangentBundle.openInclusion U ⁻¹' Γ`). This file proves that restriction

`𝓓'_Γ(M) →L[𝕜] 𝓓'_{Γ|_U}(U)`

is continuous for the normal topologies, for every set `Γ`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.restrictCLM`), and that the normal topology is
local: if `Γ` is a closed cone of nonzero covectors and the open sets `U i` cover `M`, then the
restrictions to the `U i` embed `𝓓'_Γ(M)` in the product of the spaces `𝓓'_{Γ|_{U i}}(U i)`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.isEmbedding_restrictCLM`). So continuity of a map
into `𝓓'_Γ(M)` can be checked after restriction to the members of an open cover.

## The argument

The reading of the restriction in the preferred chart of `U` at `α` is the restriction of the
reading in the preferred chart of `M` at `α`
(`TauCeti.BundleDistribution.chartReading_pullback_subtypeVal`), so continuity of the restriction
is that of Euclidean restriction (`TauCeti.WaveFrontSpace.restrictCLM`).

Conversely, let `z` be a point of the target of the preferred chart `c_α` of `M` at `α` which
corresponds to a point `β` of `U`. The chart `c_β` of `U` is centred at `β`, whereas `c_α` need not
be centred at a point of `U`; near `z`, the reading at `α` is the pullback of the reading at `β` of
the restriction to `U` along the transition `c_β ∘ c_α⁻¹`
(`TauCeti.BundleDistribution.restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph_pullback_subtypeVal`).
This pullback is continuous for the normal topologies when `Γ` is a closed cone of nonzero covectors
(`TauCeti.WaveFrontSpace.compCLMOfOpenPartialHomeomorph`), and continuity into `𝓓'_Γ(M)` may be
checked near each point of each chart target.

## Main declarations

* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.restrictCLM`: restriction to an open subset, a
  continuous linear map for the normal topologies.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_of_forall_restrictCLM`: continuity
  into `𝓓'_Γ(M)` can be checked on an open cover.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.isInducing_restrictCLM`,
  `TauCeti.BundleDistribution.ScalarWaveFrontSpace.isEmbedding_restrictCLM`: the normal topology is
  induced by the restrictions to the members of an open cover.
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_clm_of_forall_restrictCLM`: continuity
  into continuous linear maps with values in `𝓓'_Γ(M)` can be checked on an open cover.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (restriction and gluing of distributions on manifolds) and §8.2 (the space
  `𝓓'_Γ`, and wave front sets on manifolds).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and Proposition 5.1 (pullbacks).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace Topology
open scoped Manifold ContDiff Topology Distributions

namespace TauCeti.BundleDistribution.ScalarWaveFrontSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace E] [BorelSpace E] {Γ : Set (CotangentBundle I M)}
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### Restriction to an open subset -/

section Restrict

variable {U : Opens M} {Γ' : Set (CotangentBundle I U)}
  (hΓ : CotangentBundle.openInclusion U ⁻¹' Γ ⊆ Γ')

/-- **Restriction to an open subset** `U`, that is pullback along the inclusion, is a continuous
linear map from `𝓓'_Γ(M)` to `𝓓'_Γ'(U)`, for the normal topologies, for every set `Γ'` of covectors
of `U` containing the part of `Γ` over `U`. -/
def restrictCLM : ScalarWaveFrontSpace 𝕜 Γ →L[𝕜] ScalarWaveFrontSpace 𝕜 Γ' where
  toFun u := BundleTest.ChartWaveFrontSpace.mk
    (BundleDistribution.pullback u.toFunctional (ContMDiffMap.subtypeVal U)
      (BundleTest.comp_mfderiv_ne_zero_of_surjective
        fun x ↦ (bijective_mfderiv_subtype_val x).surjective))
    (by
      rw [waveFrontSet_pullback_subtypeVal]
      exact (preimage_mono u.waveFrontSet_toFunctional_subset).trans hΓ)
  map_add' u v := BundleTest.ChartWaveFrontSpace.ext (by
    simp only [BundleTest.ChartWaveFrontSpace.toFunctional_add]
    exact pullback_add _ _)
  map_smul' a u := BundleTest.ChartWaveFrontSpace.ext (by
    simp only [BundleTest.ChartWaveFrontSpace.toFunctional_smul, RingHom.id_apply]
    exact pullback_smul a _)
  cont := BundleTest.ChartWaveFrontSpace.continuous_iff.2 fun α ↦
    ((TauCeti.WaveFrontSpace.restrictCLM
      ((chartCone_preimage_openInclusion Γ α).superset.trans (chartCone_mono hΓ α))).restrictScalars
        ℝ ∘L BundleTest.ChartWaveFrontSpace.readingCLM (α : M)).continuous.congr fun u ↦
          TauCeti.WaveFrontSpace.ext (by simp)

/-- The underlying scalar distribution of the restriction to `U` is the pullback along the
inclusion of `U`. -/
@[simp]
theorem toFunctional_restrictCLM (u : ScalarWaveFrontSpace 𝕜 Γ) :
    (restrictCLM hΓ u).toFunctional =
      BundleDistribution.pullback u.toFunctional (ContMDiffMap.subtypeVal U)
        (BundleTest.comp_mfderiv_ne_zero_of_surjective
          fun x ↦ (bijective_mfderiv_subtype_val x).surjective) :=
  (rfl)

end Restrict

/-! ### Locality over an open cover -/

section Locality

variable {ι : Type*} {U : ι → Opens M} (hU : ⨆ i, U i = ⊤)
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hΓ hcone hΓ0

/-- Near a point `z` of the target of the preferred chart at `α` which corresponds to a point of
`U`, the reading at `α` of an element of `𝓓'_Γ(M)` is a continuous linear function of its
restriction to `U`. -/
private theorem exists_clm_restrictCLM_eq_readingCLM (α : M) {z : E}
    (hz : z ∈ (scalarDensityChart I α).target)
    {U : Opens M} (hzU : (scalarDensityChart I α).symm z ∈ U) :
    ∃ B : Opens E, z ∈ B ∧ (B : Set E) ⊆ (scalarDensityChart I α).target ∧
      ∃ L : ScalarWaveFrontSpace 𝕜 (CotangentBundle.openInclusion U ⁻¹' Γ) →L[ℝ]
          TauCeti.WaveFrontSpace B (chartCone I Γ α ∩ (B : Set E) ×ˢ univ),
        ∀ u : ScalarWaveFrontSpace 𝕜 Γ, L (restrictCLM subset_rfl u) =
          TauCeti.WaveFrontSpace.restrictCLM (Ω' := B)
            (Γ' := chartCone I Γ α ∩ (B : Set E) ×ˢ univ) subset_rfl
            (BundleTest.ChartWaveFrontSpace.readingCLM α u) := by
  let β : U := ⟨(scalarDensityChart I α).symm z, hzU⟩
  let D : Opens E := ⟨(scalarDensityChart I β).target, (scalarDensityChart I β).open_target⟩
  let e := (scalarDensityChart I α).symm.trans (scalarDensityChart I (β : M))
  let B : Opens E := ⟨e.source ∩ e ⁻¹' D, e.isOpen_inter_preimage D.isOpen⟩
  have hBe : (B : Set E) ⊆ e.source := inter_subset_left
  have hBD : MapsTo e B D := fun _ hw ↦ hw.2
  have hβ : β ∈ (scalarDensityChart I β).source := mem_baseSetChart_source (F := ℝ →L[ℝ] ℝ)
    (I := I) (fun x : U ↦ Trivial U ℝ x →L[ℝ] DensityBundle I U x) β
  have hzB : z ∈ B := by
    refine ⟨⟨hz, (mem_scalarDensityChart_opens_source_iff β).1 hβ⟩, ?_⟩
    have hD := (scalarDensityChart I β).map_source hβ
    rwa [scalarDensityChart_opens_apply] at hD
  -- The change of charts carries the reading of `Γ` at `β` into its reading at `α`.
  have hcov : covectorPullback e B (chartCone I (CotangentBundle.openInclusion U ⁻¹' Γ) β) ⊆
      chartCone I Γ α ∩ (B : Set E) ×ˢ univ := by
    have h := covectorPullback_chartCone_subset_chartCone_covectorPullback
      (f := (ContMDiffMap.id : C^∞⟮I, M; I, M⟯)) (Γ := Γ) α (β : M) (B := B)
      (fun w hw ↦ (ContMDiffMap.mem_chartPreimage _).2 ⟨(hBe hw).1, (hBe hw).2⟩)
    rw [ContMDiffMap.covectorPullback_id] at h
    exact (covectorPullback_mono
      ((chartCone_preimage_openInclusion Γ β).subset.trans inter_subset_left)).trans h
  refine ⟨B, hzB, fun w hw ↦ (hBe hw).1,
    ((TauCeti.WaveFrontSpace.inclusionCLM hcov ∘L
      TauCeti.WaveFrontSpace.compCLMOfOpenPartialHomeomorph e
        (contDiffOn_scalarDensityChart_symm_trans_and_symm (β : M) α).1
        (contDiffOn_scalarDensityChart_symm_trans_and_symm (β : M) α).2 hBe hBD
        (isOpen_diff_chartCone
          (CotangentBundle.isOpen_zeroSectionCompl_diff_preimage_openInclusion U hΓ) β)
        (fun _ hp _ ht ↦
          smul_mem_chartCone (CotangentBundle.smul_mem_preimage_openInclusion U hcone) hp ht)
        (fun _ hp ↦ ne_zero_of_mem_chartCone
          (CotangentBundle.snd_ne_zero_of_mem_preimage_openInclusion hΓ0) hp)).restrictScalars
        ℝ) ∘L BundleTest.ChartWaveFrontSpace.readingCLM β, fun u ↦ TauCeti.WaveFrontSpace.ext ?_⟩
  have hread : (BundleTest.ChartWaveFrontSpace.readingCLM β
      (restrictCLM (U := U) subset_rfl u)).toDistribution =
        (pullback u.toFunctional (ContMDiffMap.subtypeVal U)
          (BundleTest.comp_mfderiv_ne_zero_of_surjective
            fun x ↦ (bijective_mfderiv_subtype_val x).surjective)).chartReading β := by
    simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    TauCeti.WaveFrontSpace.toDistribution_inclusionCLM,
    TauCeti.WaveFrontSpace.toDistribution_compCLMOfOpenPartialHomeomorph,
    TauCeti.WaveFrontSpace.toDistribution_restrictCLM,
    BundleTest.ChartWaveFrontSpace.toDistribution_readingCLM, scalarChartReadings_read]
  exact (congrArg _ hread).trans
    (restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph_pullback_subtypeVal
      _ α β hBe hBD).symm

include hU

/-- **Continuity into `𝓓'_Γ(M)` can be checked on an open cover.** Let `Γ` be a cone of nonzero
covectors, closed in the complement of the zero section. A map into `𝓓'_Γ(M)` is continuous for the
normal topology as soon as its restrictions to the members of an open cover of `M` are. -/
theorem continuous_of_forall_restrictCLM {X : Type*} [tX : TopologicalSpace X]
    {f : X → ScalarWaveFrontSpace 𝕜 Γ}
    (h : ∀ i, Continuous fun x ↦ restrictCLM (U := U i) subset_rfl (f x)) : Continuous f := by
  refine BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM fun α z hz ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU ▸ Opens.mem_top ((scalarDensityChart I α).symm z))
  obtain ⟨B, hzB, hB, L, hL⟩ := exists_clm_restrictCLM_eq_readingCLM (𝕜 := 𝕜) hΓ hcone hΓ0 α hz hi
  exact ⟨B, hzB, hB, (L.continuous.comp (h i)).congr fun x ↦ hL (f x)⟩

/-- **The normal topology is induced by the restrictions to an open cover.** Let `Γ` be a cone of
nonzero covectors, closed in the complement of the zero section. The normal topology of `𝓓'_Γ(M)` is
the coarsest topology for which the restrictions to the members of an open cover of `M` are
continuous. -/
theorem isInducing_restrictCLM :
    IsInducing fun (u : ScalarWaveFrontSpace 𝕜 Γ) i ↦ restrictCLM (U := U i) subset_rfl u := by
  refine ⟨le_antisymm (continuous_iff_le_induced.1
    (continuous_pi fun i ↦ (restrictCLM subset_rfl).continuous)) ?_⟩
  -- The identity is continuous from the topology induced by the restrictions, by locality. The
  -- induced topology is passed by name, since the domain and the codomain of the identity are the
  -- same type with different topologies.
  let Φ (u : ScalarWaveFrontSpace 𝕜 Γ) (i : ι) :
    ScalarWaveFrontSpace 𝕜 (CotangentBundle.openInclusion (U i) ⁻¹' Γ) := restrictCLM subset_rfl u
  exact continuous_id_iff_le.1 (continuous_of_forall_restrictCLM (tX := .induced Φ inferInstance)
    (f := id) hU hΓ hcone hΓ0 fun i ↦
      @Continuous.comp _ _ _ (.induced Φ inferInstance) _ _ Φ (fun p ↦ p i) (continuous_apply i)
        continuous_induced_dom)

/-- **Continuity into continuous linear maps with values in `𝓓'_Γ(M)` can be checked on an open
cover.** Let `Γ` be a cone of nonzero covectors, closed in the complement of the zero section. A
family `Φ` of continuous linear maps into `𝓓'_Γ(M)` is continuous, for the topology of uniform
convergence on bounded sets, as soon as its compositions with the restrictions to the members of an
open cover of `M` are. -/
theorem continuous_clm_of_forall_restrictCLM {X Z : Type*} [AddCommGroup Z] [Module 𝕜 Z]
    [TopologicalSpace Z] [TopologicalSpace X] {Φ : X → Z →L[𝕜] ScalarWaveFrontSpace 𝕜 Γ}
    (h : ∀ i, Continuous fun a ↦ (restrictCLM (U := U i) subset_rfl).comp (Φ a)) :
    Continuous Φ :=
  (ContinuousLinearMap.continuous_iff_forall_continuous_comp
    (G := fun i ↦ ScalarWaveFrontSpace 𝕜 (CotangentBundle.openInclusion (U i) ⁻¹' Γ))
    (L := fun i ↦ restrictCLM (U := U i) subset_rfl) (isInducing_restrictCLM hU hΓ hcone hΓ0)).2 h

/-- Let `Γ` be a cone of nonzero covectors, closed in the complement of the zero section. The
restrictions to the members of an open cover of `M` embed `𝓓'_Γ(M)` in the product of the spaces of
distributions on these open sets, for the normal topologies. -/
theorem isEmbedding_restrictCLM :
    IsEmbedding fun (u : ScalarWaveFrontSpace 𝕜 Γ) i ↦ restrictCLM (U := U i) subset_rfl u :=
  -- `𝓓'_Γ(M)` is Hausdorff.
  (isInducing_restrictCLM hU hΓ hcone hΓ0).isEmbedding

end Locality

end TauCeti.BundleDistribution.ScalarWaveFrontSpace
