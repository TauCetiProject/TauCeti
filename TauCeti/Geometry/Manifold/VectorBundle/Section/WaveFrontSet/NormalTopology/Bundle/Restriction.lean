/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ExtendByZero.WaveFrontSet
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pushforward
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Restriction to open subsets in the normal topology

Let `V → M` be a smooth real vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space, let `𝕜` be a field between `ℝ` and `ℂ`,
and let `U` be an open subset of `M`. A continuous real-linear functional `T` on the tests of `V`,
with values in `𝕜`, restricts to the functional `T|_U` on the tests of `V|_U`, which pairs a test
of `V|_U` with `T` through its extension by zero (`TauCeti.BundleTest.restrictDualCLM`). The wave
front set of `T|_U` is the part `WF(T) ∩ T*U` of that of `T` over `U`
(`TauCeti.BundleTest.waveFrontSet_restrictDualCLM`). So restriction maps Hörmander's space `𝓓'_Γ`
of the functionals with wave front set in a set `Γ` of covectors
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace`) to the corresponding space on `U` for
`Γ ∩ T*U`, written here as the preimage of `Γ` under `TauCeti.CotangentBundle.openInclusion`. This
file proves that

`𝓓'_Γ(M; V) →L[𝕜] 𝓓'_{Γ ∩ T*U}(U; V|_U)`, `T ↦ T|_U`,

is continuous for the normal topologies
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.restrictCLM`), and that for a closed cone `Γ` of
nonzero covectors and an open cover `(U i)` of `M` the restrictions to the `U i` determine the
normal topology of `𝓓'_Γ(M; V)`
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.isEmbedding_pi_restrictCLM`). So convergence and
continuity in the normal topology can be checked on the members of an open cover, for instance over
the domains of charts and of bundle trivializations.

## The argument

The topology of the target is defined by the contractions `⟨T|_U, s⟩ : φ ↦ T|_U (φ s)` with the
smooth sections `s` of `V` over `U`, read in the preferred charts of `U`. Such a section need not
extend to `M`, but near each point of `U` it agrees with a smooth section `s'` of `V` over `M`. The
preferred chart of `U` at `α` is the restriction of that of `M`, so near the given point the
reading of `⟨T|_U, s⟩` is the reading of `⟨T, s'⟩`
(`TauCeti.BundleTest.restrictCLM_densityReading_smulSectionDualCLM_restrictDualCLM`), which is
continuous in `T`. Continuity is local in the charts, so this suffices.

Conversely, let `χ` be a smooth function with compact support in `U i`, equal to `1` near `x`. The
product `χ T`, extended by zero, is the pushforward of `T|_{U i}` along the inclusion of `U i` with
the cutoff `χ`, which is continuous for the normal topologies
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.cutoffPushforwardCLM`), and `T - χ T` vanishes
near `x`. So `T` depends continuously on its restrictions near every point, and continuity into
`𝓓'_Γ` is local on `M`
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.continuous_of_forall_exists_isVanishingOn_sub`).

## Main declarations

* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.restrictCLM`: restriction to an open subset, a
  continuous linear map for the normal topologies.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.isEmbedding_pi_restrictCLM`: the restrictions to
  the members of an open cover embed `𝓓'_Γ` in the product of the spaces on these members.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.continuous_iff_forall_continuous_restrictCLM`,
  `TauCeti.BundleTest.BundleDensityWaveFrontSpace.tendsto_nhds_iff_forall_restrictCLM`: continuity
  and convergence are those of the restrictions to the members of an open cover.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds and their restrictions) and §8.2 (the space
  `𝓓'_Γ` and its definition on a manifold through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

namespace TauCeti

/-! ### The preferred charts of an open subset -/

section Chart

variable {U : Opens M} (α : U)

omit [T2Space M] in
/-- A point of `U` lies in the domain of the preferred chart of `U` at `α` exactly when it lies in
the domain of the preferred chart of `M` at `α`. -/
theorem mem_scalarDensityChart_opens_source_iff {x : U} :
    x ∈ (scalarDensityChart I α).source ↔ (x : M) ∈ (scalarDensityChart I (α : M)).source := by
  simpa [baseSetChart_source, baseSet_trivializationAt_dualDensity] using
    U.mem_extChartAt_source_iff (I := I) α x

omit [T2Space M] in
/-- The preferred chart of `U` at `α` is the restriction to `U` of the preferred chart of `M`. -/
theorem scalarDensityChart_opens_apply (x : U) :
    scalarDensityChart I α x = scalarDensityChart I (α : M) x := by
  rw [coe_baseSetChart, coe_baseSetChart, U.extChartAt_apply]

omit [T2Space M] in
/-- On the target of the preferred chart of `U` at `α`, its inverse is that of the preferred chart
of `M`. -/
theorem coe_scalarDensityChart_opens_symm_apply {z : E}
    (hz : z ∈ (scalarDensityChart I α).target) :
    ((scalarDensityChart I α).symm z : M) = (scalarDensityChart I (α : M)).symm z := by
  rw [baseSetChart_target] at hz
  rw [coe_baseSetChart_symm, coe_baseSetChart_symm, U.coe_extChartAt_symm_apply α hz.1]

omit [T2Space M] in
/-- The target of the preferred chart of `U` at `α` lies in that of the preferred chart of `M`. -/
theorem scalarDensityChart_opens_target_subset :
    (scalarDensityChart I α).target ⊆ (scalarDensityChart I (α : M)).target := fun z hz ↦ by
  rw [← (scalarDensityChart I α).right_inv hz, scalarDensityChart_opens_apply]
  exact (scalarDensityChart I (α : M)).map_source
    ((mem_scalarDensityChart_opens_source_iff α).1 ((scalarDensityChart I α).map_target hz))

end Chart

/-! ### The covectors of an open subset lying in a cone -/

namespace CotangentBundle

variable {Γ : Set (CotangentBundle I M)} (U : Opens M)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- If `Γ` is closed in the complement of the zero section of `T*M`, then the set of the covectors
of `U` lying in `Γ` is closed in the complement of the zero section of `T*U`. -/
theorem isOpen_zeroSectionCompl_diff_preimage_openInclusion
    (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ)) :
    IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : U ↦ TangentSpace I x →L[ℝ] ℝ) \
      openInclusion U ⁻¹' Γ) := by
  convert hΓ.preimage (contMDiff_openInclusion (I := I) U).continuous using 1
  ext z
  simp [mem_zeroSectionCompl]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- If `Γ` is a cone, so is the set of the covectors of `U` lying in `Γ`. -/
theorem smul_mem_preimage_openInclusion
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ) :
    ∀ p ∈ openInclusion U ⁻¹' Γ, ∀ t : ℝ, 0 < t →
      TotalSpace.mk p.proj (t • p.snd) ∈ openInclusion U ⁻¹' Γ :=
  fun p hp t ht ↦ by
    rw [mem_preimage, openInclusion_mk_smul]
    exact hcone _ hp t ht

end CotangentBundle

namespace BundleDistribution

omit [T2Space M] in
/-- A covector of `U` is read in the preferred chart of `M` at `α` as it is read in that of `U`. -/
theorem readCovector_openInclusion {U : Opens M} (α : U) {p : CotangentBundle I U}
    (hp : p.proj ∈ (scalarDensityChart I α).source) :
    readCovector I (α : M) (CotangentBundle.openInclusion U p).proj
      (CotangentBundle.openInclusion U p).snd = readCovector I α p.proj p.snd := by
  have hz := (scalarDensityChart I α).map_source hp
  have hev : Subtype.val ∘ (scalarDensityChart I α).symm =ᶠ[𝓝 (scalarDensityChart I α p.proj)]
      (scalarDensityChart I (α : M)).symm :=
    eventuallyEq_of_mem ((scalarDensityChart I α).open_target.mem_nhds hz)
      fun w hw ↦ coe_scalarDensityChart_opens_symm_apply α hw
  refine (readCovector_def _ _ _).trans (Eq.trans ?_ (readCovector_def _ _ _).symm)
  refine congrArg (InnerProductSpace.toDual ℝ E).symm (ContinuousLinearMap.ext fun v ↦ ?_)
  have h1 := (Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, E)) (I := I)
    (f := (scalarDensityChart I α).symm) (x := scalarDensityChart I α p.proj) v).symm
  rw [hev.mfderiv_eq] at h1
  rw [CotangentBundle.proj_openInclusion, ← scalarDensityChart_opens_apply]
  exact (CotangentBundle.openInclusion_snd_apply U p _).trans
    (congrArg p.snd ((Manifold.tangentSpaceOpenEquiv_symm_apply _ _).trans h1.symm))

omit [T2Space M] in
/-- Over a part `B` of the target of the preferred chart of `U` at `α`, the covectors of `Γ` read in
the chart of `M` are the readings in the chart of `U` of the covectors of `U` lying in `Γ`. -/
theorem chartCone_inter_subset_chartCone_preimage_openInclusion {U : Opens M} (α : U)
    (Γ : Set (CotangentBundle I M)) {B : Set E} (hB : B ⊆ (scalarDensityChart I α).target) :
    chartCone I Γ (α : M) ∩ B ×ˢ univ ⊆
      chartCone I (CotangentBundle.openInclusion U ⁻¹' Γ) α ∩ B ×ˢ univ := by
  rintro q ⟨hq, hqB⟩
  refine ⟨?_, hqB⟩
  obtain ⟨p, hp, hps, rfl⟩ := mem_chartCone_iff.1 hq
  have hpU := coe_scalarDensityChart_opens_symm_apply α (hB hqB.1)
  rw [(scalarDensityChart I (α : M)).left_inv hps] at hpU
  obtain ⟨z, rfl⟩ : p ∈ range (CotangentBundle.openInclusion (I := I) U) := by
    rw [CotangentBundle.range_openInclusion]
    exact (CotangentBundle.mem_overOpen U p).2 (by rw [← hpU]; exact Subtype.property _)
  rw [CotangentBundle.proj_openInclusion] at hps
  have hz := (mem_scalarDensityChart_opens_source_iff α).2 hps
  exact mem_chartCone_iff.2 ⟨z, hp, hz,
    Prod.ext ((scalarDensityChart_opens_apply α _).trans
      (by rw [CotangentBundle.proj_openInclusion])) (readCovector_openInclusion α hz).symm⟩

end BundleDistribution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

namespace BundleTest

open BundleDistribution

/-- On the source of the preferred chart `c_α`, the test on `M` extended from a test function `φ` on
the chart target is `φ ∘ c_α`. -/
private theorem chartTestCLM_trivial_apply (α : M)
    (φ : 𝓓(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℝ)) {x : M}
    (hx : x ∈ (scalarDensityChart I α).source) :
    (trivializationAt ℝ (Trivial M ℝ) α).chartTestCLM (scalarDensityChart I α)
      (contMDiffOn_baseSetChart _ α) (by simp)
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) φ) x =
      φ (scalarDensityChart I α x) := by
  rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx]
  simp

omit [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- The extension by zero of the test `φ s` of `V|_U` is `φ s` on `U`. -/
private theorem extendByZeroCLM_smulSectionCLM_apply {U : Opens M}
    (s : Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯)
    (φ : BundleTest I ℝ (Trivial U ℝ)) (x : U) :
    extendByZeroCLM (I := I) (F := F) (V := V) (smulSectionCLM s φ) x =
      φ x • (show V x from s x) :=
  (extendByZeroCLM_apply_of_mem _ x).trans (smulSectionCLM_apply (I := I) (F := F)
    (V := (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) s φ x)

omit [FiniteDimensional ℝ F] in
/-- **Contractions of a restriction, read in a chart.** Let `s` be a smooth section of `V` over `U`
and `s'` one over `M` which agree on the part of `U` which the preferred chart of `U` at `α` reads
in `B`. On `B`, the contraction `⟨T|_U, s⟩` read in the chart of `U` is the contraction `⟨T, s'⟩`
read in the preferred chart of `M`. -/
theorem restrictCLM_densityReading_smulSectionDualCLM_restrictDualCLM {U : Opens M} (α : U)
    (T : BundleTest I F V →L_c[ℝ] 𝕜)
    (s : Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯) (s' : Cₛ^∞⟮I; F, V⟯)
    {B : Opens E} (hB : (B : Set E) ⊆ (scalarDensityChart I α).target)
    (hs : ∀ w ∈ B, s' ((scalarDensityChart I α).symm w) = s ((scalarDensityChart I α).symm w)) :
    (Distribution.restrictCLM (densityReading (smulSectionDualCLM s
        (restrictDualCLM (I := I) (F := F) (V := V) T)) α) : 𝓓'(B, ℂ)) =
      Distribution.restrictCLM (densityReading (smulSectionDualCLM s' T) (α : M)) := by
  have hB' : (B : Set E) ⊆ (scalarDensityChart I (α : M)).target :=
    fun w hw ↦ scalarDensityChart_opens_target_subset α (hB hw)
  ext φ
  rw [Distribution.restrictCLM_apply, Distribution.restrictCLM_apply, densityReading_def,
    densityReading_def, Trivialization.chartComponent_apply, Trivialization.chartComponent_apply,
    smulSectionDualCLM_apply, smulSectionDualCLM_apply]
  -- `restrictDualCLM_apply` is stated on the unbundled pullback, which `rw` does not see.
  erw [restrictDualCLM_apply]
  refine congrArg (fun t ↦ algebraMap 𝕜 ℂ (T t)) (BundleTest.ext fun x ↦ ?_)
  rw [smulSectionCLM_apply]
  by_cases hxU : x ∈ U
  · lift x to U using hxU
    refine (extendByZeroCLM_smulSectionCLM_apply s _ x).trans ?_
    by_cases hx : x ∈ (scalarDensityChart I α).source
    · have hx' := (mem_scalarDensityChart_opens_source_iff α).1 hx
      rw [chartTestCLM_trivial_apply α _ hx, chartTestCLM_trivial_apply (α : M) _ hx',
        TestFunction.coe_monoCLM_of_le le_rfl hB, TestFunction.coe_monoCLM_of_le le_rfl hB',
        ← scalarDensityChart_opens_apply]
      by_cases hxB : scalarDensityChart I α x ∈ B
      · have h := hs _ hxB
        rw [(scalarDensityChart I α).left_inv hx] at h
        exact congrArg _ h.symm
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxB (φ.tsupport_subset h), zero_smul,
          zero_smul]
    · have hx' := mt (mem_scalarDensityChart_opens_source_iff α).2 hx
      rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx,
        Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx', zero_smul,
        zero_smul]
  · rw [extendByZeroCLM_apply_of_notMem _ hxU]
    by_cases hx : x ∈ (scalarDensityChart I (α : M)).source
    · rw [chartTestCLM_trivial_apply (α : M) _ hx, TestFunction.coe_monoCLM_of_le le_rfl hB',
        image_eq_zero_of_notMem_tsupport (f := φ) fun h ↦ ?_, zero_smul]
      have h' := coe_scalarDensityChart_opens_symm_apply α (hB (φ.tsupport_subset h))
      rw [(scalarDensityChart I (α : M)).left_inv hx] at h'
      exact hxU (h' ▸ Subtype.property _)
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx, zero_smul]

namespace BundleDensityWaveFrontSpace

variable [LindelofSpace M] {Γ : Set (CotangentBundle I M)}

variable (𝕜) in
/-- **Restriction to an open subset is continuous in the normal topology.** For an open subset `U`
of `M`, the restriction `T ↦ T|_U` (`TauCeti.BundleTest.restrictDualCLM`) of functionals on the
tests of `V` is a continuous linear map from `𝓓'_Γ` to the functionals on the tests of `V|_U` with
wave front set in `Γ ∩ T*U`, for the normal topologies. The set `Γ` is arbitrary. -/
def restrictCLM (U : Opens M) [LindelofSpace U] :
    BundleDensityWaveFrontSpace F V 𝕜 Γ →L[𝕜]
      BundleDensityWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) 𝕜
        (CotangentBundle.openInclusion U ⁻¹' Γ) :=
  let A : BundleDensityWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜]
      BundleDensityWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) 𝕜
        (CotangentBundle.openInclusion U ⁻¹' Γ) :=
    { toFun u := mk (restrictDualCLM (I := I) (F := F) (V := V) u.toFunctional)
        ((waveFrontSet_restrictDualCLM u.toFunctional).trans_subset
          (preimage_mono u.waveFrontSet_toFunctional_subset))
      map_add' u v := ext (by simp only [map_add, toFunctional_mk])
      map_smul' a u := ext (by
        simp only [map_smul, toFunctional_mk, RingHom.id_apply]
        exact restrictDualCLM_smul a _) }
  ⟨A, continuous_iff.2 fun s ↦ ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM
    fun α z hz ↦ by
      -- A section `s'` of `V` on `M` which agrees with `s` near `x = c_α⁻¹ z`.
      set x := (scalarDensityChart I α).symm z
      obtain ⟨s', -, -, hs'⟩ :=
        ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset_of_opens s
          (isCompact_singleton (x := x))
      rw [nhdsSet_singleton] at hs'
      obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hs'
      let B : Opens E := ⟨(scalarDensityChart I α).target ∩ (scalarDensityChart I α).symm ⁻¹' t,
        (scalarDensityChart I α).isOpen_inter_preimage_symm hto⟩
      have hB : (B : Set E) ⊆ (scalarDensityChart I α).target := inter_subset_left
      refine ⟨B, ⟨hz, hxt⟩, hB, ?_⟩
      refine ((TauCeti.WaveFrontSpace.restrictCLM (Ω' := B)
        (chartCone_inter_subset_chartCone_preimage_openInclusion α Γ hB)).continuous.comp
          ((ChartWaveFrontSpace.readingCLM (α : M)).continuous.comp
            (contractCLM s').continuous)).congr fun u ↦ TauCeti.WaveFrontSpace.ext ?_
      simp only [Function.comp_apply, TauCeti.WaveFrontSpace.toDistribution_restrictCLM,
        ChartWaveFrontSpace.toDistribution_readingCLM, densityChartReadings_read,
        toFunctional_contractCLM, A, toFunctional_mk]
      exact (restrictCLM_densityReading_smulSectionDualCLM_restrictDualCLM α u.toFunctional s s' hB
        fun w hw ↦ ht _ hw.2).symm⟩

-- Not `@[simp]`: `ContinuousMap.coe_mk` rewrites the pullback bundle in the type of the left-hand
-- side, so tagging this theorem is a `simpNF` violation.
/-- The restriction `TauCeti.BundleTest.BundleDensityWaveFrontSpace.restrictCLM` is
`TauCeti.BundleTest.restrictDualCLM`. -/
theorem toFunctional_restrictCLM (U : Opens M) [LindelofSpace U]
    (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) :
    (restrictCLM 𝕜 U u).toFunctional =
      restrictDualCLM (I := I) (F := F) (V := V) u.toFunctional :=
  toFunctional_mk _ _

/-! ### The normal topology is local on an open cover -/

variable (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- The covectors of `U` lying in `Γ`, pushed forward along the inclusion of `U`, lie in `Γ`. -/
private theorem covectorPushforward_subtypeVal_subset (U : Opens M) (C : Set U) :
    ContMDiffMap.covectorPushforward (⟨Subtype.val, contMDiff_subtypeVal⟩ : C^∞⟮I, U; I, M⟯) C
      (CotangentBundle.openInclusion U ⁻¹' Γ) ⊆ Γ := by
  rintro ⟨y, η⟩ hp
  obtain ⟨x, -, rfl, h⟩ := ContMDiffMap.mem_covectorPushforward.1 hp
  replace h : TotalSpace.mk x (η ∘L mfderiv I I (Subtype.val : U → M) x) ∈
      CotangentBundle.openInclusion U ⁻¹' Γ ∨
        (η ≠ 0 ∧ η ∘L mfderiv I I (Subtype.val : U → M) x = 0) := h
  rw [Manifold.mfderiv_subtype_val] at h
  rcases h with h | ⟨h0, h⟩
  · have hη : CotangentBundle.openInclusion U (TotalSpace.mk x
        (η ∘L (Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap)) =
          TotalSpace.mk (x : M) η :=
      CotangentBundle.ext (CotangentBundle.proj_openInclusion U _) fun v ↦
        (CotangentBundle.openInclusion_snd_apply U _ v).trans
          (congrArg η ((Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply v))
    rw [mem_preimage, hη] at h
    exact h
  · refine absurd (ContinuousLinearMap.ext fun v ↦ ?_) h0
    obtain ⟨w, rfl⟩ := (Manifold.tangentSpaceOpenEquiv (I := I) x).surjective v
    exact DFunLike.congr_fun h w

include hΓ hcone hΓ0 in
/-- For a compactly supported smooth function `χ` on `U`, there is a continuous linear map from the
functionals on the tests of `V|_U` with wave front set in `Γ ∩ T*U` to `𝓓'_Γ`, namely `T ↦ χ T`
extended by zero, which recovers a functional from its restriction to `U` on the tests supported
where `χ = 1`. It is the pushforward along the inclusion of `U` with the cutoff `χ`. -/
private theorem exists_extendCLM {U : Opens M} [LindelofSpace U] (χ : C^∞⟮I, U; ℝ⟯)
    (hχ : HasCompactSupport χ) :
    ∃ L : BundleDensityWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) 𝕜
        (CotangentBundle.openInclusion U ⁻¹' Γ) →L[𝕜] BundleDensityWaveFrontSpace F V 𝕜 Γ,
      ∀ (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) (r : BundleTest I F V),
        (∀ y, r y ≠ 0 → ∃ hy : y ∈ U, χ ⟨y, hy⟩ = 1) →
          (L (restrictCLM 𝕜 U u)).toFunctional r = u.toFunctional r := by
  let j : C^∞⟮I, U; I, M⟯ := ⟨Subtype.val, contMDiff_subtypeVal⟩
  let L := cutoffPushforwardCLM (V := V) (F := F) (𝕜 := 𝕜)
    (CotangentBundle.isOpen_zeroSectionCompl_diff_preimage_openInclusion U hΓ)
    (CotangentBundle.smul_mem_preimage_openInclusion U hcone)
    (fun p hp ↦ mt (CotangentBundle.openInclusion_snd_eq_zero_iff U).2 (hΓ0 _ hp)) χ hχ j
  refine ⟨inclusionCLM (covectorPushforward_subtypeVal_subset U _) ∘L L, fun u r hr ↦ ?_⟩
  have h1 : (L (restrictCLM 𝕜 U u)).toFunctional r =
      (restrictCLM 𝕜 U u).toFunctional (Pullback.cutoffCompCLM χ hχ j r) :=
    (DFunLike.congr_fun (toFunctional_cutoffPushforwardCLM _ _ _ χ hχ j _) r).trans
      (Pullback.cutoffPushforwardCLM_apply χ hχ j _ r)
  refine (DFunLike.congr_fun (toFunctional_inclusionCLM _ _) r).trans (h1.trans ?_)
  rw [toFunctional_restrictCLM]
  refine (restrictDualCLM_apply _ _).trans (congrArg _ (BundleTest.ext fun y ↦ ?_))
  by_cases hyU : y ∈ U
  · have hy : χ ⟨y, hyU⟩ • r y = r y := by
      by_cases hy : r y = 0
      · rw [hy, smul_zero]
      · obtain ⟨_, h⟩ := hr y hy
        rw [h, one_smul]
    exact (extendByZeroCLM_apply_of_mem _ ⟨y, hyU⟩).trans
      ((Pullback.cutoffCompCLM_apply χ hχ j r ⟨y, hyU⟩).trans hy)
  · exact (extendByZeroCLM_apply_of_notMem _ hyU).trans
      (not_not.1 fun h ↦ hyU (hr y (Ne.symm h)).1)

include hΓ hcone hΓ0 in
/-- **Continuity into `𝓓'_Γ` is local on an open cover.** Let `Γ` be a cone of nonzero covectors of
`M`, closed in the complement of the zero section, and let the open sets `U i` cover `M`. A map `f`
into `𝓓'_Γ` is continuous exactly when all the restrictions `a ↦ f a|_{U i}` are. -/
theorem continuous_iff_forall_continuous_restrictCLM {ι X : Type*} [tX : TopologicalSpace X]
    {U : ι → Opens M} [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤)
    {f : X → BundleDensityWaveFrontSpace F V 𝕜 Γ} :
    Continuous f ↔ ∀ i, Continuous fun a ↦ restrictCLM 𝕜 (U i) (f a) := by
  refine ⟨fun hf i ↦ (restrictCLM 𝕜 (U i)).continuous.comp hf, fun hf ↦
    continuous_of_forall_exists_isVanishingOn_sub fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x ∈ U i := by simpa using hU.ge (Opens.mem_top x)
  obtain ⟨χ, hχc, hχ⟩ := (isCompact_singleton
    (x := (⟨x, hi⟩ : U i))).exists_contMDiffMap_one_nhds_hasCompactSupport I
  rw [nhdsSet_singleton] at hχ
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hχ
  obtain ⟨L, hL⟩ := exists_extendCLM (F := F) (V := V) (𝕜 := 𝕜) hΓ hcone hΓ0 χ hχc
  refine ⟨Subtype.val '' t, ((U i).isOpenEmbedding'.isOpenMap t hto).mem_nhds ⟨_, hxt, rfl⟩,
    fun a ↦ L (restrictCLM 𝕜 (U i) (f a)), L.continuous.comp (hf i),
    fun a ↦ isVanishingOn_iff.2 fun r hr ↦ ?_⟩
  refine sub_eq_zero.2 (hL (f a) r fun y hy ↦ ?_).symm
  obtain ⟨z, hz, rfl⟩ := hr (subset_closure hy)
  exact ⟨z.property, ht z hz⟩

include hΓ hcone hΓ0 in
/-- **The normal topology is local on an open cover.** Let `Γ` be a cone of nonzero covectors of
`M`, closed in the complement of the zero section, and let the open sets `U i` cover `M`. The
restrictions to the `U i` embed `𝓓'_Γ` in the product of the corresponding spaces on the `U i`: a
functional is determined by its restrictions, and the normal topology is the coarsest one for which
all the restrictions are continuous. -/
theorem isEmbedding_pi_restrictCLM {ι : Type*} {U : ι → Opens M} [∀ i, LindelofSpace (U i)]
    (hU : ⨆ i, U i = ⊤) :
    Topology.IsEmbedding fun (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) i ↦
      restrictCLM 𝕜 (U i) u := by
  let Φ := fun (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) i ↦ restrictCLM 𝕜 (U i) u
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1
    (continuous_pi fun i ↦ (restrictCLM 𝕜 (U i)).continuous)) ?_⟩, fun u v huv ↦ ext ?_⟩
  · exact continuous_id_iff_le.1 ((continuous_iff_forall_continuous_restrictCLM
      (tX := .induced Φ inferInstance) (f := id) hΓ hcone hΓ0 hU).2 fun i ↦
        continuous_iff_le_induced.2 (induced_compose (f := Φ) (g := fun p ↦ p i) ▸
          induced_mono (continuous_apply i).le_induced))
  · exact ext_restrictDualCLM hU fun i ↦ by
      simpa only [toFunctional_restrictCLM] using congrArg toFunctional (congrFun huv i)

include hΓ hcone hΓ0 in
/-- **Convergence in `𝓓'_Γ` is local on an open cover.** Let `Γ` be a cone of nonzero covectors of
`M`, closed in the complement of the zero section, and let the open sets `U i` cover `M`. A net
converges in `𝓓'_Γ` exactly when all its restrictions to the `U i` converge. -/
theorem tendsto_nhds_iff_forall_restrictCLM {ι κ : Type*} {U : ι → Opens M}
    [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤) {l : Filter κ}
    {f : κ → BundleDensityWaveFrontSpace F V 𝕜 Γ} {u : BundleDensityWaveFrontSpace F V 𝕜 Γ} :
    Tendsto f l (𝓝 u) ↔
      ∀ i, Tendsto (fun a ↦ restrictCLM 𝕜 (U i) (f a)) l (𝓝 (restrictCLM 𝕜 (U i) u)) :=
  (isEmbedding_pi_restrictCLM hΓ hcone hΓ0 hU).tendsto_nhds_iff.trans tendsto_pi_nhds

end BundleDensityWaveFrontSpace

end BundleTest

end TauCeti
